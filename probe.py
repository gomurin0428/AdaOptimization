"""Repeats a command and looks at the processes of a round that does not end.

probe.py SECONDS LIMIT AT_ONCE NAME COMMAND...: starts rounds for SECONDS,
AT_ONCE at a time; a round that takes more than LIMIT seconds is stuck. For
the first two stuck rounds: the processes, and the stacks of each.
"""

import os
import signal
import subprocess
import sys
import tempfile
import time

seconds, limit, at_once = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
name, command = sys.argv[4], sys.argv[5:]


def shell(text):
    done = subprocess.run(text, shell=True, capture_output=True, text=True,
                          errors="replace")
    return done.stdout + done.stderr


def look(group):
    print(shell("ps -axo pid,ppid,pgid,stat,etime,time,command"
                f" | awk 'NR == 1 || $3 == {group}'"), flush=True)
    pids = shell("ps -axo pid,pgid | awk '$2 == %d {print $1}'" % group)
    for pid in pids.split():
        if sys.platform == "darwin":
            text = shell(f"sudo sample {pid} 1 -mayDie")
            head = text.find("Call graph:")
            tail = text.find("Total number in stack")
            text = text[head:tail] if head >= 0 else text
        else:
            text = shell(f"sudo gdb -p {pid} -batch -ex 'thread apply all bt'"
                         " 2>/dev/null | grep '^#\\|^Thread'")
        print(f"---- stacks of {pid}\n{text[:7000]}", flush=True)
        if sys.platform == "darwin" and len(text) < 300:
            text = shell(f"sudo lldb -p {pid} --batch -o 'bt all' 2>&1")
            print(f"---- lldb on {pid}\n{text[:5000]}", flush=True)


running, rounds, stuck, failed, longest = [], 0, 0, 0, 0.0
start = time.monotonic()
while running or time.monotonic() - start < seconds:
    while len(running) < at_once and time.monotonic() - start < seconds:
        log = tempfile.TemporaryFile("w+")
        running.append((subprocess.Popen(
            command, stdout=log, stderr=log, start_new_session=True),
            time.monotonic(), log))
        rounds += 1
    for entry in list(running):
        process, begin, log = entry
        took = time.monotonic() - begin
        if process.poll() is not None:
            longest = max(longest, took)
            failed += process.returncode != 0
            running.remove(entry)
        elif took > limit:
            stuck += 1
            if stuck <= 2:
                print(f"==== {name}: round {rounds} is stuck after {took:.0f} s")
                look(process.pid)
                log.seek(0)
                print("---- its output\n" + log.read()[-9000:], flush=True)
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            running.remove(entry)
    time.sleep(0.02)
if sys.platform == "darwin" and (stuck or failed):
    print(shell("ls -lt ~/Library/Logs/DiagnosticReports"
                " /Library/Logs/DiagnosticReports 2>/dev/null | head -12"))
print(f"RESULT {name}: {rounds} rounds, {stuck} stuck, {failed} failed, "
      f"longest good one {longest:.1f} s", flush=True)
