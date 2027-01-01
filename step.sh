#!/bin/bash
# step.sh CASE: builds the HiGHS in the current folder and solves the case.
# Exit 0: still wrong, 1: right, 125: no answer. For "git bisect run".
here=$(cd "$(dirname "$0")" && pwd)
cmake -S . -B "$here/build" -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=OFF > "$here/cmake.log" 2>&1 || { tail -5 "$here/cmake.log"; exit 125; }
cmake --build "$here/build" --parallel 4 > "$here/build.log" 2>&1 || { tail -5 "$here/build.log"; exit 125; }
printf 'threads = 1\nmip_rel_gap = 0\nmip_abs_gap = 1e-9\n' > "$here/options.txt"
rm -f "$here/solution.txt"
presolve=choose; [ "$1" = value ] && presolve=off
timeout 120 "$here/build/bin/highs" --options_file "$here/options.txt" --presolve $presolve --solution_file "$here/solution.txt" "$here/cases/$1.mps" > "$here/solve.log" 2>&1
status=$(sed -n '/^Model status/{n;p;q}' "$here/solution.txt")
value=$(sed -n 's/^Objective //p' "$here/solution.txt" | head -1)
echo "ANSWER $(git log -1 --format='%h %cs') $1: $status $value"
case "$1:$status:$value" in
  infeasible:Infeasible:*) exit 0;;
  infeasible:Optimal:1|infeasible:Optimal:1.0*|infeasible:Optimal:0.99999*) exit 1;;
  unbounded:Infeasible:*) exit 0;;
  unbounded:*nbounded*) exit 1;;
  value:Optimal:-70.44*) exit 0;;
  value:Optimal:-70.21*) exit 1;;
  *) tail -20 "$here/solve.log"; exit 125;;
esac
