#!/bin/bash
# The check of restated/: every theorem of the kernel that is a chain over the eleven lines of the readings, or over the
# nine of prelude/Nine.lean, and binds a letter-free line the prelude does not write, stated over the lines of
# prelude/Prelude.lean and proved from them; with other theorems over those lines (README.md).
#   bash restated/check.sh WORK   from the Lean folder; WORK: a folder where `bash check.sh WORK` has built the command of
#                                 the audits (WORK/axioms/AuditCmd.olean) and the checks of prelude/, native/, lemmas/
#                                 and results/ their modules (WORK/prelude, WORK/native, WORK/lemmas, WORK/results)
# The Lean folder's check.sh runs it after those four and before the whitelist; alone, it needs Lean on the path.
# JOBS (default 4): the number of files Lean builds at once.
# 1. The files: TieRoots.lean (ties proved once, the roots), TiePlaces.lean (the places of a tie in a word) and one file
#    Restated<M>.lean for each module M whose theorems are written over the prelude.
# 2. The form of every file: `module`, then `prelude`; TieRoots and TiePlaces import Frame of lemmas/ alone, the others
#    modules of ../prelude, ../ternary (the kernel's, which prelude/check.sh builds into WORK/prelude), ../lemmas and
#    ../results, TieRoots and TiePlaces, and no file of restated/ but these two; outside its comments none of the words
#    and signs that results/check.sh bans; and the roots of the library Restated in ../lakefile.toml are the files.
# 3. Lean builds every file, the modules of prelude/, lemmas/ and results/ on its path, and prints nothing.
# 4. The statements (same_restated.py, on a scan by ../axioms/ScanRows.lean of the built files, and one of every module the
#    whitelist reads over the lines but the kernel's): the theorems are those of statements.sha256, each in its module,
#    under its name, with its binders in their order and its statement, none missing and none more; and every chain over
#    the eleven lines or the nine that the other folders hold has its theorem here, with its statement and its binders, but
#    the letter-free lines, in whose place stand, at the first, the lines of the prelude it binds or that derive the
#    pulls and the meet it binds. The scans stay in WORK/restated-scan, where ../check.sh reads them for the statements of
#    the other folders (../statements.py).
# 5. The audit (a Lean file written into WORK/restated-scan, one `import all` and one `#audit` for each file): every
#    constant depends on no axiom, and no theorem names a recursor.
set -u
D=$(cd "$(dirname "$0")" && pwd); L=$(cd "$D/.." && pwd); W=${1:?usage: check.sh WORK}; ok=1
W=$(cd "$W" && pwd); O="$W/restated"; S="$W/restated-scan"; rm -rf "$O" "$S"; mkdir -p "$O" "$S"; export KERNEL_LEAN_WORK="$W"
J=${JOBS:-4}
[ -f "$W/axioms/AuditCmd.olean" ] || { echo "FAIL: $W/axioms has no built AuditCmd"; exit 1; }
for f in prelude/SixRead lemmas/FrameFifths results/GroupRules native/NativeSteps; do
  [ -f "$W/$f.olean" ] || { echo "FAIL: $W has no built $f"; exit 1; }
done
lm() {  # LEAN_PATH, output, folder of the source, source stem, [.olean]: Lean run by ../leanmemo.py
  LEAN_PATH="$1" python3 -I -B "$L/leanmemo.py" "$2" "$3" "$4" ${5:+"$5"}
}
mods() {  # folder of the work folder -> its modules, one a line, sorted
  (cd "$W/$1" && ls *.olean | sed 's/\.olean$//' | grep -vx ScanCmd | LC_ALL=C sort)
}
driver() {  # file, modules...: a file that imports ScanRows and the modules and scans them
  local f=$1; shift
  { echo "import ScanRows"; for m in "$@"; do echo "import $m"; done; echo; echo "#scanRows $*"; } > "$f"
}
# WORK/restated holds the built files alone, which the whitelist reads; the scans and the audit are in
# WORK/restated-scan, on no tree's path
PL="$O:$W/prelude:$W/lemmas:$W/results"; PN="$W/native:$W/prelude"
# 2. the form
python3 -I - "$D" <<'PY' || ok=0
import os, re, sys, tomllib
d = sys.argv[1]; bad = 0
BAN = [r'\baxiom\b', r'\bopaque\b', r'\bunsafe\b', r'\bextern\b', r'\bimplemented_by\b', r'\bpartial\b',
       r'\binductive\b', r'\bstructure\b', r'\bclass\b', r'\binstance\b', r'\bdef\b', r'\babbrev\b', r'\bEq\b',
       r'\bAnd\b', r'\bOr\b', r'\bExists\b', r'\bFalse\b', r'\bTrue\b', r'\bNat\b', r'\bClassical\b', r'\.rec\b',
       r'\.recOn\b', r'\.casesOn\b', r'\.brecOn\b', r'noConfusion', r'\bmatch\b', r'\bby\b', r'\bsorry\b',
       r'\bprivate\b', r'\bprotected\b', r'\b(?:theorem|def|abbrev|namespace)\s+(?:[^\s.]+\.)*_', r'«',
       r'\bdecide\b', r'native_decide', r'∃', r'∧', r'∨', r'¬', r'=(?!>)(?<!:=)']
# the modules a file of restated/ may import: those of the folders of the lines and of the kernel's theorems
OUTSIDE = {g[:-len('.lean')] for e in ('prelude', 'ternary', 'lemmas', 'results')
           for g in os.listdir(os.path.join(d, '..', e)) if g.endswith('.lean')}
for f in sorted(os.listdir(d)):
    if not f.endswith('.lean'): continue
    t = open(os.path.join(d, f), encoding='utf-8').read()
    c = re.sub(r'/-.*?-/', ' ', t, flags=re.S); c = re.sub(r'--[^\n]*', ' ', c)
    if not t.startswith('module\n\nprelude\n'): print(f'FAIL form {f}: not module, then prelude'); bad = 1
    for b in BAN:
        if re.search(b, c): print(f'FAIL form {f}: has {b}'); bad = 1
    imps = re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(\S+)\s*$', c, re.M)
    if not imps or (f.startswith('Restated') and not set(imps) <= OUTSIDE | {'TieRoots', 'TiePlaces'}) \
            or (not f.startswith('Restated') and imps != ['Frame']):
        print(f'FAIL form {f}: imports {imps}'); bad = 1
files = {f[:-len('.lean')] for f in os.listdir(d) if f.endswith('.lean')}
with open(os.path.join(d, '..', 'lakefile.toml'), 'rb') as fh:
    roots = [r for lib in tomllib.load(fh)['lean_lib'] if lib['name'] == 'Restated' for r in lib['roots']]
if len(roots) != len(set(roots)) or set(roots) != files: print('FAIL form: the roots of Restated in lakefile.toml are not the files'); bad = 1
if not bad: print('form: every file module and prelude, importing the modules of the lines, of the kernel, the roots and the places alone')
sys.exit(bad)
PY
# 3. Lean
build() {  # file stem: its build, Lean's messages in WORK/restated/STEM.out, its exit code in STEM.rc
  lm "$PL" "$O/$1.out" "$D" "$1" "$O/$1.olean"; echo $? > "$O/$1.rc"
}
MODS=$(cd "$D" && ls Restated*.lean | sed 's/\.lean$//' | LC_ALL=C sort); FILES="TieRoots TiePlaces $MODS"
build TieRoots & build TiePlaces & wait
n=0
for m in $MODS; do
  build "$m" & n=$((n + 1)); [ $((n % J)) = 0 ] && wait
done
wait
for m in $FILES; do
  [ "$(cat "$O/$m.rc" 2> /dev/null)" = 0 ] || { echo "FAIL lean $m"; head -5 "$O/$m.out"; ok=0; continue; }
  [ -s "$O/$m.out" ] && { echo "FAIL $m: Lean printed"; head -5 "$O/$m.out"; ok=0; }
done
# 4. the statements
lm "$S" "$S/ScanRows.out" "$L/axioms" ScanRows "$S/ScanRows.olean" || { echo "FAIL lean ScanRows"; head -5 "$S/ScanRows.out"; exit 1; }
driver "$S/ScanLines.lean" $(mods prelude; mods lemmas; mods results); driver "$S/ScanNative.lean" $(mods native)
driver "$S/ScanRestated.lean" $MODS
lm "$S:$PL" "$S/ScanLines.out" "$S" ScanLines || { echo "FAIL the scan of the lines"; head -5 "$S/ScanLines.out"; ok=0; }
lm "$S:$PN" "$S/ScanNative.out" "$S" ScanNative || { echo "FAIL the scan of native/"; head -5 "$S/ScanNative.out"; ok=0; }
lm "$S:$PL" "$S/ScanRestated.out" "$S" ScanRestated || { echo "FAIL the scan of restated/"; head -5 "$S/ScanRestated.out"; ok=0; }
python3 -I -B "$D/same_restated.py" "$D/statements.sha256" "$S/ScanLines.out" "$S/ScanNative.out" -- "$S/ScanRestated.out" \
  > "$S/same.out" 2>&1 && cat "$S/same.out" || { echo "FAIL the statements"; grep FAIL "$S/same.out" | head -5; ok=0; }
# 5. the audit
{ echo module; echo; echo "import AuditCmd"; for m in $FILES; do echo "import all $m"; done; echo
  for m in $FILES; do echo "#audit $m"; done; } > "$S/AuditRestated.lean"
lm "$PL:$W/axioms" "$S/audit.out" "$S" AuditRestated \
  || { echo "FAIL the audit"; grep -E "AXIOM|RECURSOR|error" "$S/audit.out" | head -5; ok=0; }
a=$(grep -c "constants, no axiom, no recursor named by a theorem" "$S/audit.out")
[ "$a" = "$(printf '%s\n' $FILES | grep -c .)" ] || { echo "FAIL the audit: $a modules audited"; ok=0; }
grep -qE "AXIOM|RECURSOR|error" "$S/audit.out" && { echo "FAIL the audit"; ok=0; }
c=$(grep -o "[0-9]* constants, no axiom" "$S/audit.out" | awk '{s += $1} END {print s + 0}')
if [ $ok = 1 ]; then
  echo "counts: $(cat "$D"/Restated*.lean | grep -c '^theorem ') theorems in $(printf '%s\n' $MODS | grep -c .) files, on $(grep -c '^theorem ' "$D/TieRoots.lean") roots and $(grep -c '^theorem ' "$D/TiePlaces.lean") places; $c constants audited, none depends on an axiom"
  echo "RESTATED: ALL GOOD"
else echo "RESTATED: FAILED"; exit 1; fi
