#!/bin/sh
# For "git bisect run": 0 while GNAT crashes, 1 once it compiles the two
# files, 125 if this version cannot be built or does something else.
work=$1
commit=$(git -C "$work/gcc" log -1 --format='%h %cs %s')
start=$(date +%s)
build() { make -C "$work/build" -j4 all-gcc > "$work/make.log" 2>&1; }
configure() {
  rm -rf "$work/build"; mkdir "$work/build"
  (cd "$work/build" && ../gcc/configure --enable-languages=ada,c --disable-bootstrap --disable-multilib \
     --disable-libsanitizer --disable-nls --enable-checking=release CC='ccache gcc' CXX='ccache g++' > "$work/configure.log" 2>&1)
}
[ -d "$work/build" ] || configure
if ! build && ! { configure; build; }; then
  echo "STEP cannot be built: $commit"; tail -5 "$work/make.log"; exit 125
fi
rm -rf "$work/rts"; mkdir "$work/rts"
cp "$work"/gcc/gcc/ada/libgnat/*.ad[sb] "$work/rts"
rm -f "$work"/rts/*__*
cp "$work/gcc/gcc/ada/libgnat/system-linux-x86.ads" "$work/rts/system.ads"
cd "$work/crash" || exit 128
"$work/build/gcc/gnat1" -quiet -I "$work/rts" p.adb -o p.s > "$work/out.txt" 2>&1
status=$?
took=$(($(date +%s) - start))
if [ $status = 0 ]; then echo "STEP compiles ($took s): $commit"; exit 1; fi
if grep -q "GNAT BUG DETECTED" "$work/out.txt"; then echo "STEP crashes ($took s): $commit"; exit 0; fi
echo "STEP something else ($took s): $commit"; head -5 "$work/out.txt"; exit 125
