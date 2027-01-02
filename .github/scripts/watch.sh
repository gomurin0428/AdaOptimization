#!/usr/bin/env bash
# Every 20 seconds: the memory in use and the largest processes; ends the run
# of AdaMutant with the first mutant.
while sleep 20; do
  echo "watch $(date +%T)" \
    "$(free -m | awk '/^Mem/{m = $3 " of " $2} /^Swap/{s = $3 " of " $2}
         END{print "memory " m " MB, swap " s " MB:"}')" \
    "$(ps -eo rss=,etimes=,args= --sort=-rss | head -4 | awk '{
         name = $3; sub(".*/", "", name); file = ""
         for (i = 4; i <= NF; i++)
           if ($i ~ /\.ad[bs]$/) { file = $i; sub(".*/", "", file) }
         printf "%s %s %d MB %d s; ", name, file, $1 / 1024, $2 }')"
  if grep -qs '^\[' .adamutant/console.txt; then
    echo "watch: the first mutant"
    pkill -TERM -x adamutant
    break
  fi
done
