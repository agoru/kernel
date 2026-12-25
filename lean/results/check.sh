#!/bin/bash
# The check of results/: the derivations of the article's results that are not the kernel's own theorems or the
# general lemmas, each over the lines it names.
#   bash results/check.sh WORK     from the Lean folder; WORK: a folder where `bash check.sh WORK` has built the command
#                                  of the audits (WORK/axioms/AuditCmd.olean), `prelude/check.sh` the prelude's
#                                  modules (WORK/prelude) and `lemmas/check.sh` the lemmas (WORK/lemmas)
# The Lean folder's check.sh runs it after lemmas/; alone, it needs Lean on the path. JOBS (default 4): the number of
# files Lean builds at once.
# 1. The generated files, each byte for byte what its generator writes (the table of README.md). Five sets are written
#    into WORK/results alone and not kept, being large: CollapseL1 (by src/collapse/gen_collapse.py, with
#    CollapseForms), Places1 to Places8 (src/places/gen_places.py, from the pin src/places/places.pin; the table it
#    prints compared with src/places/places.table), the chains of the mirror at length three, P_*, Q_*,
#    Mirror3Ties and Mirror3 (src/mirror/gen_mirror3.py), and the chains of the collapse at length five,
#    Collapse5C2_* and Collapse5C6_* (src/collapse5/gen_collapse5.py; the table of its certificates compared with
#    src/collapse5/collapse5.table). The .lean files of results/ are those of the table and the sources written by
#    hand, and no other.
# 2. The form of every .lean file of results/ and of those written into WORK/results: `module`, then `prelude`; it
#    imports files of results/, of WORK/results, of prelude/ and of lemmas/ alone; outside its comments none of
#    `axiom`, `opaque`, `unsafe`, `extern`, `implemented_by`, `partial`, `inductive`, `structure`, `class`, `instance`,
#    `def`, `abbrev`, `Eq`, `And`, `Or`, `Exists`, `False`, `True`, `Nat`, `Classical`, a recursor, `noConfusion`,
#    `match`, `by`, `sorry`, `decide`, or the symbols of a connective or of an equation.
# 3. Lean builds every file in the order of its imports with WORK/prelude, WORK/lemmas and WORK/results alone on its
#    path, and prints nothing but, for each `#print axioms` line, that the constant depends on no axiom; the places'
#    own check: their eleven lines those of prelude/Prelude.lean, word for word; and the same for
#    every binder named as a line in Collapse5.lean, Star.lean, Tetra.lean, BraidSquares.lean, Apart.lean,
#    ApartCollapse.lean, TurnHosts.lean and CubeShadows.lean (src/common/lines.py).
# 4. The audit (../axioms/AuditResults.lean, the command `#audit` of ../axioms/AuditCmd.lean): every constant of the
#    modules of results/, of CollapseL1, of the places, of Mirror3Ties and Mirror3 and of the collapse at length five
#    depends on no axiom, and no theorem names a recursor.
set -u
D=$(cd "$(dirname "$0")" && pwd); L=$(cd "$D/.." && pwd); W=${1:?usage: check.sh WORK}; ok=1
W=$(cd "$W" && pwd); P="$W/prelude"; M="$W/lemmas"; O="$W/results"; G="$O/gen"; rm -rf "$O"; mkdir -p "$G"
export KERNEL_LEAN_WORK="$W"
J=${JOBS:-4}
[ -f "$W/axioms/AuditCmd.olean" ] || { echo "FAIL: $W/axioms has no built AuditCmd"; exit 1; }
[ -f "$P/SixRead.olean" ] || { echo "FAIL: $P has no built prelude"; exit 1; }
[ -f "$M/FrameFifths.olean" ] || { echo "FAIL: $M has no built lemmas"; exit 1; }
SRC="Apart ApartCollapse Interp Simplex ClosingDown MetaMirror MetaClose Pal Collapse5 Star"
GEN="AptChains BackChains BraidSquares ChiKernel ClosingEquiv CollapseForms CollapseFrames CubeCancel CubeClosings
  CubeShadows CubeTurns GroupReading Helices HostBonds Hosts Layout LevelsFrame LinearLevels MetaInst Readings Split11 SplitConv Tetra
  TurnHosts"
S="$D/src"
py() { python3 -I -B "$@"; }
# 1. the generated files
{ py "$S/apart/gen_apt.py" "$G/AptChains.lean" \
  && py "$S/backward/gen_back.py" "$G/BackChains.lean" \
  && py "$S/twin/chains.py" kernel "$G/ChiKernel.lean" \
  && py "$S/equiv/gen_equiv.py" "$G/ClosingEquiv.lean" \
  && py "$S/collapse/gen_collapse.py" "$L/prelude/Prelude.lean" "$S/collapse/len3.json" "$G" \
  && py "$S/collapse/gen_collapse_frames.py" "$G/CollapseForms.lean" "$L/lemmas/FrameCubes.lean" \
       "$L/lemmas/FrameFifths.lean" "$L/lemmas/SixSpine.lean" "$G/CollapseFrames.lean" \
  && py "$S/cancel/gen_cancel.py" "$G/CubeCancel.lean" \
  && py "$S/shells/gen_closings.py" "$G/CubeClosings.lean" \
  && py "$S/turns/gen_turns.py" "$G/CubeTurns.lean" \
  && py "$S/orbits/gen_orbits.py" "$G" \
  && py "$S/group/gen_group.py" "$G" \
  && py "$S/shells/gen_layout.py" "$G/Layout.lean" \
  && py "$S/hosts/gen_hosts.py" "$G/Hosts.lean" \
  && py "$S/hosts/gen_host_bonds.py" "$G/HostBonds.lean" \
  && py "$S/levels/gen_linear.py" "$G/LinearLevels.lean" \
  && py "$S/levels/gen_levels_frame.py" "$G/LinearLevels.lean" "$G/LevelsFrame.lean" \
  && py "$S/levels/gen_helices.py" "$G/HostBonds.lean" "$G/Helices.lean" \
  && py "$S/tetra/gen_tetra.py" "$L/prelude/Prelude.lean" "$G/Tetra.lean" \
  && py "$S/braidsq/gen_braidsq.py" "$L/prelude/Prelude.lean" "$G/BraidSquares.lean" \
  && py "$S/meta/gen_inst.py" "$G" \
  && py "$S/readings/gen_readings.py" "$G" \
  && py "$S/count/gen_split.py" "$G/Split11.lean" Split11 "1,2 3,4 5,6 1,10 3,12" \
  && py "$S/count/gen_split.py" conv "$G/SplitConv.lean" SplitConv \
       "2,1,2 4,3,4 6,5,6 10,1,10 12,3,12 2,1,4 2,1,6 2,3,12 2,1,18 10,1,30 2,1,36" \
  && py "$S/places/gen_places.py" write "$S/places/places.pin" "$O" > "$G/places.table" \
  && py "$S/mirror/gen_mirror3.py" "$O" \
  && py "$S/collapse5/gen_collapse5.py" write "$O" > "$G/collapse5.table"; } > "$G/gen.out" 2>&1 \
  || { echo "FAIL the generators"; tail -3 "$G/gen.out"; ok=0; }
mv "$G/CollapseL1.lean" "$O/" 2> /dev/null
for f in $GEN; do
  cmp -s "$G/$f.lean" "$D/$f.lean" || { echo "FAIL $f.lean: not what its generator writes"; ok=0; }
done
cmp -s "$G/places.table" "$S/places/places.table" || { echo "FAIL places.table: not what gen_places.py prints"; ok=0; }
cmp -s "$G/collapse5.table" "$S/collapse5/collapse5.table" \
  || { echo "FAIL collapse5.table: not what gen_collapse5.py prints"; ok=0; }
have=$(cd "$D" && ls *.lean | sed 's/\.lean$//' | LC_ALL=C sort | tr '\n' ' ')
want=$(printf '%s\n' $SRC $GEN | LC_ALL=C sort | tr '\n' ' ')
[ "$have" = "$want" ] || { echo "FAIL the .lean files of results/ are $have, not $want"; ok=0; }
PLACES=$(cd "$O" && ls Places*.lean 2> /dev/null | sed 's/\.lean$//' | LC_ALL=C sort | tr '\n' ' ')
CHAINS=$(cd "$O" && ls P_*.lean Q_*.lean 2> /dev/null | sed 's/\.lean$//' | LC_ALL=C sort | tr '\n' ' ')
C5A=$(sed -n 1p "$O/collapse5.order" 2> /dev/null); C5B=$(sed -n 2p "$O/collapse5.order" 2> /dev/null)
[ -n "$PLACES" ] && [ -n "$CHAINS" ] && [ -f "$O/Mirror3.lean" ] && [ -f "$O/CollapseL1.lean" ] && [ -n "$C5A" ] \
  && [ -n "$C5B" ] \
  || { echo "FAIL the files written into WORK/results"; ok=0; }
# 2. the form
py - "$D" "$O" "$L/prelude" "$L/lemmas" <<'PY' || ok=0
import os, re, sys
d, o, pre, lem = sys.argv[1:5]
def code(t):   # the text outside comments, read left to right as Lean reads it
    out, depth, i = [], 0, 0
    outside, inside = re.compile(r'--|/-|-/'), re.compile(r'/-|-/')
    while True:
        m = (outside if depth == 0 else inside).search(t, i)
        if m is None: break
        if depth == 0: out.append(t[i:m.start()])
        if m.group() == '--':
            j = t.find('\n', m.end()); i = len(t) if j < 0 else j; continue
        if m.group() == '/-': depth += 1
        elif depth > 0: depth -= 1
        else: out.append(m.group())
        i = m.end()
    if depth == 0: out.append(t[i:])
    return ''.join(out)
lean = lambda p: {f[:-5]: os.path.join(p, f) for f in os.listdir(p) if f.endswith('.lean')}
files = {**lean(o), **lean(d)}
known = set(files) | set(lean(pre)) | set(lean(lem))
BAN = [r'\baxiom\b', r'\bopaque\b', r'\bunsafe\b', r'\bextern\b', r'\bimplemented_by\b', r'\bpartial\b',
       r'\binductive\b', r'\bstructure\b', r'\bclass\b', r'\binstance\b', r'\bdef\b', r'\babbrev\b', r'\bEq\b',
       r'\bAnd\b', r'\bOr\b', r'\bExists\b', r'\bFalse\b', r'\bTrue\b', r'\bNat\b', r'\bClassical\b', r'\.rec\b',
       r'\.recOn\b', r'\.casesOn\b', r'\.brecOn\b', r'noConfusion', r'\bmatch\b', r'\bby\b', r'\bsorry\b',
       r'\bdecide\b', r'native_decide', r'∃', r'∧', r'∨', r'¬', r'=(?!>)(?<!:=)']
bad = 0
for f in sorted(files):
    t = open(files[f], encoding='utf-8').read()
    if not t.startswith('module\n\nprelude\n'): print(f'FAIL form {f}: not module, then prelude'); bad = 1
    c = code(t)
    for b in BAN:
        if re.search(b, c): print(f'FAIL form {f}: has {b}'); bad = 1
    for imp in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(.*)$', c, re.M):
        for m in imp.split():
            if m not in known: print(f'FAIL form {f}: imports {m}'); bad = 1
print(f'form: {len(files)} files, module and prelude, no axiom, definition, type, recursor, connective, equation or '
      'tactic' if not bad else 'form: FAILED')
sys.exit(bad)
PY
# 3. Lean, in the order of the imports: each round's files at once, a round after the one it imports
build() {  # build MODULE: Lean prints nothing but the lines of `#print axioms` that say no axiom
  local src="$D/$1.lean"; [ -f "$src" ] || src="$O/$1.lean"
  LEAN_PATH="$P:$M:$O" python3 -I -B "$L/leanmemo.py" "$O/$1.out" "$(dirname "$src")" "$1" "$O/$1.olean"
  echo $? > "$O/$1.rc"
}
export -f build; export D L O P M
round() { printf '%s\n' "$@" | xargs -P "$J" -I{} bash -c 'build {}'; }
# the collapse at length five: each chain of modules in the order of its imports, the two beside the rounds
for m in $C5A; do build "$m"; done & for m in $C5B; do build "$m"; done &
round Apart ApartCollapse Interp Star Tetra Hosts HostBonds LevelsFrame CubeClosings ClosingDown ClosingEquiv MetaMirror Pal \
  AptChains BackChains CubeCancel Readings Split11 SplitConv CollapseL1 \
  Mirror3Ties $PLACES
round Simplex MetaClose CollapseForms BraidSquares CubeTurns CubeShadows LinearLevels Helices Layout GroupReading ChiKernel \
  $CHAINS
round MetaInst CollapseFrames Mirror3 TurnHosts
wait
round Collapse5
for m in $SRC $GEN CollapseL1 Mirror3Ties Mirror3 $PLACES $CHAINS $C5A $C5B; do
  [ "$(cat "$O/$m.rc" 2> /dev/null)" = 0 ] || { echo "FAIL lean $m"; head -5 "$O/$m.out" 2> /dev/null; ok=0; continue; }
  grep -v "does not depend on any axioms" "$O/$m.out" | grep -q . && { echo "FAIL $m: Lean printed"; head -5 "$O/$m.out"; ok=0; }
done
py "$S/places/gen_places.py" check "$O" "$L/prelude/Prelude.lean" > "$G/places.out" 2>&1 \
  || { echo "FAIL the places' check"; grep FAIL "$G/places.out" | head -5; ok=0; }
py "$S/common/lines.py" "$L/prelude/Prelude.lean" "$D/Collapse5.lean" "$D/Star.lean" "$D/Tetra.lean" \
  "$D/BraidSquares.lean" "$D/Apart.lean" "$D/ApartCollapse.lean" "$D/TurnHosts.lean" "$D/CubeShadows.lean" \
  > "$G/lines.out" 2>&1 \
  || { echo "FAIL the lines of Collapse5, Star, Tetra, BraidSquares, Apart, ApartCollapse, TurnHosts and CubeShadows"
       grep FAIL "$G/lines.out" | head -5; ok=0; }
# 4. the audit
LEAN_PATH="$P:$M:$O:$W/axioms" python3 -I -B "$L/leanmemo.py" "$O/audit.out" "$L/axioms" AuditResults \
  || { echo "FAIL the audit"; grep -E "AXIOM|RECURSOR|error" "$O/audit.out" | head -5; ok=0; }
c=$(grep -o "[0-9]* constants, no axiom" "$O/audit.out" | awk '{s += $1} END {print s + 0}')
[ "$c" -gt 0 ] || { echo "FAIL the audit: no constant audited"; ok=0; }
if [ $ok = 1 ]; then
  n=$(cat "$D"/*.lean "$O"/CollapseL1.lean "$O"/Mirror3*.lean "$O"/Places*.lean "$O"/Collapse5C*.lean | grep -c '^theorem')
  echo "counts: $n theorems in results/ and the files written by its generators, of which the places' conditionals $(grep -o '[0-9]* of them with one tie' "$G/places.out" | cut -d' ' -f1) and the mirror at the $(grep -o 'pairs of three letters: [0-9]*' "$G/gen.out" | grep -o '[0-9]*$') pairs of three letters; $c constants audited, none depends on an axiom"
  echo "RESULTS: ALL GOOD"
else echo "RESULTS: FAILED"; exit 1; fi
