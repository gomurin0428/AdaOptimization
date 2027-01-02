#!/usr/bin/env bash
# Stops AdaMutant where a compiler takes much memory or time, prints the
# sources that it compiles, and compiles them again with other switches.
set +e
python3 tests/mutation_shards.py --since "$SINCE" $SHARD --concurrency 1 > run.txt 2>&1 &
run=$!
unit=""
for i in $(seq 1 900); do
  sleep 3
  kill -0 $run 2>/dev/null || { echo "AdaMutant has ended"; cat run.txt | tail -30; exit 1; }
  line=$(ps -eo rss=,etimes=,args= --sort=-rss | grep "[g]nat1 " | head -1)
  set -- $line
  if [ $((i % 7)) = 0 ] && [ -n "$line" ]; then
    echo "watch $(date +%T) $(( $1 / 1024 )) MB $2 s $(echo "$line" | grep -o '[^/ ]*\.ad[bs]' | head -1)"
  fi
  if grep -qs '^\[' .adamutant/console.txt; then echo "watch: the first mutant"; break; fi
  if [ -n "$line" ] && { [ "$1" -gt 4000000 ] || [ "$2" -gt 200 ]; }; then
    echo "$line" | cut -c1-1500
    unit=$(echo "$line" | grep -o '[^/ ]*\.ad[bs]' | head -1)
    break
  fi
done
pkill -KILL -x adamutant; sleep 1; pkill -KILL -x gprbuild; pkill -KILL -x gnat1; sleep 1
tail -5 run.txt
cd .adamutant/sandbox/1 || exit 0
wc -lc src/optimization-*.ad? | sort -rn -k2 | head -12
unit=${unit:-optimization-tableau.adb}
echo "unit $unit"
base=${unit%.ad?}
if [ "$MEASURE" = no ]; then
for file in src/$base.adb src/$base.ads $(ls tests/adamutant_schemata* src/adamutant_schemata* 2>/dev/null); do
  [ -f "$file" ] && sed "s#^#SRC $file|#" "$file"
done
for f in src/*.ad?; do
  case "$f" in "src/$base".ad?) ;; *) grep -q ADAMUTANT_ACTIVE "$f" && sed "s#^#SRC $f|#" "$f" ;; esac
done
exit 0
fi
measure() {
  python3 - "$@" <<'PY'
import resource, subprocess, sys, time
label, limit, *command = sys.argv[1:]
def less(): resource.setrlimit(resource.RLIMIT_AS, (int(limit) << 20, int(limit) << 20))
start = time.time()
try:
    r = subprocess.run(command, preexec_fn=less, stdout=open(f"/tmp/{label}.txt", "w"), stderr=subprocess.STDOUT, timeout=600).returncode
except subprocess.TimeoutExpired:
    r = "stopped"
print(f"measure {label}: exit {r}, {time.time() - start:.0f} s, {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024} MB", flush=True)
PY
  pkill -KILL -x gnat1
}
compile="gprbuild -q -p -f -u -c -P optimization_tests.gpr"
measure as-it-is-fast 13000 $compile -XADAOPT_CONTRACT_CHECKS=proved $unit
measure expanded 13000 $compile $unit -cargs:Ada -O0 -gnatG; wc -lc /tmp/expanded.txt
measure O0 13000 $compile $unit -cargs:Ada -O0
measure O1 13000 $compile $unit -cargs:Ada -O1
measure O1-no-debug 13000 $compile $unit -cargs:Ada -O1 -g0
measure no-debug 13000 $compile $unit -cargs:Ada -g0
measure no-var-tracking 13000 $compile $unit -cargs:Ada -fno-var-tracking
measure no-inline 13000 $compile $unit -cargs:Ada -fno-inline
measure as-it-is 13000 $compile $unit
measure report 13000 $compile $unit -cargs:Ada -O1 -ftime-report; sort -t'(' -k2 /tmp/report.txt | head -80
