"""signals.py LIBRARY [TIMES]: what loading the library changes in a process:
blocked signals, threads, and whether SIGTERM still ends a program that is
started afterwards. With TIMES, loads and unloads it that often first."""

import _ctypes
import ctypes
import os
import signal
import subprocess
import sys
import threading
import time


def blocked():
    return sorted(int(s) for s in signal.pthread_sigmask(signal.SIG_BLOCK, []))


def threads():
    if sys.platform == "darwin":
        text = subprocess.run(["ps", "-M", str(os.getpid())],
                              capture_output=True, text=True).stdout
        return len(text.splitlines()) - 1
    return len(os.listdir("/proc/self/task"))


def child():
    process = subprocess.Popen(["sleep", "30"])
    time.sleep(0.3)
    process.terminate()
    try:
        return f"ends it ({process.wait(3)})"
    except subprocess.TimeoutExpired:
        process.kill()
        process.wait()
        return "DOES NOT END IT"


def look(when):
    print(f"RESULT {when}: {threads()} threads, {len(blocked())} signals "
          f"blocked {blocked()}; SIGTERM to a new program {child()}", flush=True)


look("before loading")
if len(sys.argv) > 2:
    for _ in range(int(sys.argv[2])):
        library = ctypes.CDLL(sys.argv[1])
        assert library.adaopt_version() == 1
        _ctypes.dlclose(library._handle)
        thread = threading.Thread(target=lambda: None)
        thread.start()
        thread.join()
    look(f"after loading and unloading {sys.argv[2]} times")
library = ctypes.CDLL(sys.argv[1])
assert library.adaopt_version() == 1
look("after loading")
