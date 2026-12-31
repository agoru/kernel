#!/bin/bash
# The check of results/: the derivations of the article's results that are not the kernel's own theorems or the
# general lemmas, each over the lines it names.
#   bash results/check.sh WORK     from the Lean folder; WORK: a folder where `bash check.sh WORK` has built the command
#                                  of the audits (WORK/axioms/AuditCmd.olean), `prelude/check.sh` the prelude's
#                                  modules (WORK/prelude) and `lemmas/check.sh` the lemmas (WORK/lemmas)
# The Lean folder's check.sh runs it after lemmas/; alone, it needs Lean on the path. JOBS (default 4): the number of
# files Lean builds at once.
# 1. The files: the .lean files of results/ are the thirty-eight of FILES below, and no other.
# 2. The form of every .lean file of results/: `module`, then `prelude`; it imports files of results/, of prelude/ and
#    of lemmas/ alone; outside its comments none of
#    `axiom`, `opaque`, `unsafe`, `extern`, `implemented_by`, `partial`, `inductive`, `structure`, `class`, `instance`,
#    `def`, `abbrev`, `Eq`, `And`, `Or`, `Exists`, `False`, `True`, `Nat`, `Classical`, a recursor, `noConfusion`,
#    `match`, `by`, `sorry`, `decide`, `private`, `protected`, a declared name with a component that begins with `_`, a name quoted in `«»`, or the symbols of a connective or of an equation.
# 3. Lean builds every file in the order of its imports with WORK/prelude, WORK/lemmas and WORK/results alone on its
#    path, and prints nothing but, for each `#print axioms` line, that the constant depends on no axiom; and
#    every binder named as a line in Star.lean, Tetra.lean, BraidSquares.lean, ApartCollapse.lean and the files of
#    RP below is one of the eleven lines of prelude/Nine.lean and prelude/Exchanges.lean (the text that
#    prelude/eleven.py writes), word for word (lines.py).
# 4. The audit (../axioms/AuditResults.lean, the command `#audit` of ../axioms/AuditCmd.lean): every constant of the
#    modules of results/ depends on no axiom, and no theorem names a recursor.
set -u
D=$(cd "$(dirname "$0")" && pwd); L=$(cd "$D/.." && pwd); W=${1:?usage: check.sh WORK}; ok=1
W=$(cd "$W" && pwd); P="$W/prelude"; M="$W/lemmas"; O="$W/results"; G="$O/full"; rm -rf "$O"; mkdir -p "$G"
export KERNEL_LEAN_WORK="$W"
J=${JOBS:-4}
[ -f "$W/axioms/AuditCmd.olean" ] || { echo "FAIL: $W/axioms has no built AuditCmd"; exit 1; }
[ -f "$P/SixRead.olean" ] || { echo "FAIL: $P has no built prelude"; exit 1; }
[ -f "$M/FrameFifths.olean" ] || { echo "FAIL: $M has no built lemmas"; exit 1; }
# the files of results/; RP: those whose lines are read word for word with Star, Tetra, BraidSquares and ApartCollapse
RP="ApartForms BondRules ClosingPairs ClosingSteps Collapse5 CollapseAtCubes CollapseAtFifths CollapseCubes
  CollapseForms Copies HeapBlocks LayerRules LetterTrade LettersApart Levels MergeMoves MirrorThree Moves Normal
  PlaceRules ReadBackwards TowerRules Turns"
FILES="ApartCollapse Interp Simplex ClosingDown MetaMirror MetaClose Pal Star $RP BackChains BraidSquares ChiKernel
  CubeCancel CubeClosings GroupReading GroupRules HostBonds Hosts LinearLevels MetaInst Readings Split11
  SplitConv Tetra"
py() { python3 -I -B "$@"; }
# 1. the files; and the eleven lines as one text, prelude/Nine.lean with its three exchanges replaced by the six and sym
# and trans by the meet (prelude/eleven.py), for the check of the lines word for word below
have=$(cd "$D" && ls *.lean | sed 's/\.lean$//' | LC_ALL=C sort | tr '\n' ' ')
want=$(printf '%s\n' $FILES | LC_ALL=C sort | tr '\n' ' ')
[ "$have" = "$want" ] || { echo "FAIL the .lean files of results/ are $have, not $want"; ok=0; }
py "$L/prelude/eleven.py" "$L/prelude/Nine.lean" "$G/eleven.txt" || { echo "FAIL eleven.py"; ok=0; }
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
       r'\bprivate\b', r'\bprotected\b', r'\b(?:theorem|def|abbrev|namespace)\s+(?:[^\s.]+\.)*_', r'«',
       r'\bdecide\b', r'native_decide', r'∃', r'∧', r'∨', r'¬', r'=(?!>)(?<!:=)']
bad = n = 0
for f in sorted(files):
    t = open(files[f], encoding='utf-8').read()
    if not t.startswith('module\n\nprelude\n'): print(f'FAIL form {f}: not module, then prelude'); bad = 1
    c = code(t)
    n += len(re.findall(r'^theorem ', c, re.M))
    for b in BAN:
        if re.search(b, c): print(f'FAIL form {f}: has {b}'); bad = 1
    for imp in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(.*)$', c, re.M):
        for m in imp.split():
            if m not in known: print(f'FAIL form {f}: imports {m}'); bad = 1
print(f'form: {len(files)} files, module and prelude, no axiom, definition, type, recursor, connective, equation or '
      'tactic' if not bad else 'form: FAILED')
open(os.path.join(o, 'full', 'theorems'), 'w').write(f'{n}\n')
sys.exit(bad)
PY
# 3. Lean, in the order of the imports: each round's files at once, a round after the one it imports
build() {  # build MODULE: Lean prints nothing but the lines of `#print axioms` that say no axiom
  LEAN_PATH="$P:$M:$O" python3 -I -B "$L/leanmemo.py" "$O/$1.out" "$D" "$1" "$O/$1.olean"
  echo $? > "$O/$1.rc"
}
export -f build; export D L O P M
round() { printf '%s\n' "$@" | xargs -P "$J" -I{} bash -c 'build {}'; }
round ApartCollapse Interp Star Tetra Hosts HostBonds CubeClosings ClosingDown MetaMirror MetaClose Pal Simplex \
  BackChains CubeCancel Readings Split11 SplitConv HeapBlocks Levels Turns Copies Normal Moves ApartForms \
  BondRules MergeMoves BraidSquares
round LinearLevels GroupReading ChiKernel MetaInst LettersApart LetterTrade ClosingPairs CollapseForms LayerRules
round GroupRules CollapseCubes MirrorThree Collapse5 ClosingSteps TowerRules PlaceRules
round CollapseAtCubes ReadBackwards
round CollapseAtFifths
for m in $FILES; do
  [ "$(cat "$O/$m.rc" 2> /dev/null)" = 0 ] || { echo "FAIL lean $m"; head -5 "$O/$m.out" 2> /dev/null; ok=0; continue; }
  grep -v "does not depend on any axioms" "$O/$m.out" | grep -q . && { echo "FAIL $m: Lean printed"; head -5 "$O/$m.out"; ok=0; }
done
py "$D/lines.py" "$G/eleven.txt" "$D/Star.lean" "$D/Tetra.lean" \
  "$D/BraidSquares.lean" "$D/ApartCollapse.lean" $(for m in $RP; do printf '%s ' "$D/$m.lean"; done) \
  > "$G/lines.out" 2>&1 \
  || { echo "FAIL the lines of Star, Tetra, BraidSquares, ApartCollapse and the sources of RP"
       grep FAIL "$G/lines.out" | head -5; ok=0; }
# 4. the audit
LEAN_PATH="$P:$M:$O:$W/axioms" python3 -I -B "$L/leanmemo.py" "$O/audit.out" "$L/axioms" AuditResults \
  || { echo "FAIL the audit"; grep -E "AXIOM|RECURSOR|error" "$O/audit.out" | head -5; ok=0; }
c=$(grep -o "[0-9]* constants, no axiom" "$O/audit.out" | awk '{s += $1} END {print s + 0}')
[ "$c" -gt 0 ] || { echo "FAIL the audit: no constant audited"; ok=0; }
if [ $ok = 1 ]; then
  echo "counts: $(cat "$G/theorems") theorems in results/; $c constants audited, none depends on an axiom"
  echo "RESULTS: ALL GOOD"
else echo "RESULTS: FAILED"; exit 1; fi
