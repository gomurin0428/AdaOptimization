# The known cases with the program, then random ones with the library
set -e
HIGHS=$(find build -name highs -type f -perm -u+x | head -1)
LIB=$(dirname "$(find build -name 'libhighs.so*' | head -1)")
for model in mip/false_infeasible.mps mip/false_infeasible_order.lp mip/false_infeasible.lp; do
  echo "$model: $("$HIGHS" "$model" | grep -E '^  (Status|Primal bound)' | tr -s ' ' | tr '\n' ' ')"
done
g++ -O2 -std=c++17 -I highs/highs -I build hunt.cpp -L "$LIB" -lhighs -Wl,-rpath,"$PWD/$LIB" -o hunt 2> hunt.log || { head -30 hunt.log; exit 1; }
start=$(date +%s)
for part in 0 1 2 3; do ./hunt $((part * 150000)) 150000 > hunt_$part.txt & done
wait
echo "600000 random programs in $(($(date +%s) - start)) s"
grep -h "^ *[0-9]* \(right\|WRONG\)" hunt_?.txt | awk '{n = $1; $1 = ""; seen[$0] += n} END {for (k in seen) printf "%8d%s\n", seen[k], k}' | sort -k2
grep -h -A40 "^number" hunt_0.txt | head -60
