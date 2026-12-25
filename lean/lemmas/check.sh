#!/bin/bash
# The check of lemmas/: the general lemmas over the rules of the prelude that name no letter, and their corollaries.
#   bash lemmas/check.sh WORK      from the Lean folder; WORK: a folder where `bash check.sh WORK` has built the command
#                                  of the audits (WORK/axioms/AuditCmd.olean) and `prelude/check.sh` the prelude's
#                                  modules (WORK/prelude)
# The Lean folder's check.sh runs it after prelude/; alone, it needs Lean on the path.
# 1. The generated files, each byte for byte what its generator writes:
#    - paths.tsv, the chains of the ties of strings, found by src/search_str.py over the kernel's copies;
#    - SpinePow and SpineShift (src/gen_pow.py, src/gen_shift.py), the clause at the frames of the odd powers, the
#      place lemma at the lengths of a row the corollaries use, and the tails of rows of unequal lengths results/ uses;
#    - SpineFrames (src/gen_spine_frames.py), the clause at a frame of words moved to the frames of the lap shift, of
#      a row that passes the loads and of the conjugation;
#    - SixSpine, the kernel's theorems as corollaries of the lemmas, through the steps src/gen_cor.py,
#      src/gen_frame3.py, src/gen_frame_cor.py, src/gen_orbit.py, src/gen_closure.py and src/gen_six_spine.py, whose
#      intermediate files are written into WORK/lemmas/gen and not built (its text then through ../relabel.py);
#    - Loops, the closing loops (src/gen_loops.py writes the chains, LoopsChain, into WORK/lemmas; src/gen_loops_orb.py
#      writes the loops from them, through ../relabel.py, and then LoopsChain again, each chain one application of the
#      chain that carries it, a loop of Loops or the chain of an earlier file that loop is read from; LoopsChain is
#      built after Loops);
#    - FrameCubes and FrameFifths (src/gen_frames.py, through ../relabel.py), the corollaries at the frames of the
#      cubes and of the fifth powers;
#    - SpineTwin (src/gen_twin.py), the chains of paths.tsv carried to the twin;
#    - ShellBonds (src/gen_shell.py), over the tetrahedral assembly of ../native/NativeCubeShell.lean read over a
#      variable sort of words by src/shell_over_var.py into WORK/lemmas.
#    The .lean files of lemmas/ are those and the sources written by hand, and no other.
# 2. The form of every .lean file of lemmas/: `module`, then `prelude`; it imports files of lemmas/, of prelude/ and the
#    two written into WORK/lemmas alone, and no file of prelude/ that imports SixRead, itself or through the files of
#    prelude/ it imports (so no lemma reaches a theorem of the kernel read over the lines); outside its comments none of `axiom`, `opaque`, `unsafe`, `extern`,
#    `implemented_by`, `partial`, `inductive`, `structure`, `class`, `instance`, `Eq`, `And`, `Or`, `Exists`, `False`,
#    `True`, `Nat`, `Classical`, a recursor, `noConfusion`, `match`, `by`, `sorry`, `decide`, or the symbols of a
#    connective or of an equation; a `def` only in FrameCubes and FrameFifths, each the reading of a corollary at the
#    frame.
# 3. Lean builds every file in the order of its imports with WORK/prelude and WORK/lemmas alone on its path, and prints
#    nothing but, for each `#print axioms` line, that the constant depends on no axiom.
# 4. The statements (../axioms/SameLemmas.lean): each corollary of SixSpine has the statement of the kernel's theorem
#    of its name read over the lines in SixRead, and each loop the statement of its chain, the letters and the lines
#    each takes included, binder names and kinds included.
# 5. The audit (../axioms/AuditLemmas.lean, the command `#audit` of ../axioms/AuditCmd.lean): every constant of the
#    modules of lemmas/ depends on no axiom, and no theorem names a recursor.
set -u
D=$(cd "$(dirname "$0")" && pwd); L=$(cd "$D/.." && pwd); W=${1:?usage: check.sh WORK}; ok=1
W=$(cd "$W" && pwd); P="$W/prelude"; O="$W/lemmas"; G="$O/gen"; rm -rf "$O"; mkdir -p "$G"
[ -f "$W/axioms/AuditCmd.olean" ] || { echo "FAIL: $W/axioms has no built AuditCmd"; exit 1; }
[ -f "$P/SixRead.olean" ] || { echo "FAIL: $P has no built prelude"; exit 1; }
SRC="Spine SpineSix SpineCentre SpineTurns SpineMirror SpinePad"
GEN="SpinePow SpineShift SpineFrames SixSpine Loops FrameCubes FrameFifths SpineTwin ShellBonds"
ORDER="Spine SpineSix SpinePow SpineShift SpineFrames SpineCentre SpineTurns SpineMirror SpinePad SixSpine Loops FrameCubes FrameFifths SpineTwin ShellBonds"
S="$D/src"
py() { python3 -I -B "$@"; }
# 1. the generated files
py "$S/search_str.py" "$P" > "$G/paths.tsv" || { echo "FAIL search_str.py"; ok=0; }
cmp -s "$G/paths.tsv" "$D/paths.tsv" || { echo "FAIL paths.tsv: not what the search finds"; ok=0; }
py "$S/gen_pow.py" "$G/SpinePow.lean" > /dev/null || { echo "FAIL gen_pow.py"; ok=0; }
py "$S/gen_shift.py" "$G/SpineShift.lean" 8 10 12 4:0 6:0 10:0 12:0 2:6 4:12 6:18 > /dev/null || { echo "FAIL gen_shift.py"; ok=0; }
py "$S/gen_spine_frames.py" "$G/SpineFrames.lean" > /dev/null || { echo "FAIL gen_spine_frames.py"; ok=0; }
cp "$L/prelude/SixRead.lean" "$L/prelude/Any3.lean" "$G/"
{ py "$S/gen_cor.py" "$P" "$G/SixRead.lean" "$G/SpineCor.lean" "$G/cor.tsv" "$D/paths.tsv" \
  && py "$S/gen_frame3.py" "$G/SixRead.lean" "$G/SpineCor.lean" "$G" \
  && py "$S/gen_frame_cor.py" "$P" "$G/SixRead.lean" "$G" "$G/SpineFrameCor.lean" "$G/framecor.tsv" \
  && py "$S/gen_orbit.py" "$G/SpineCor.lean" "$G/SpineOrb.lean" "$G/orb.tsv" \
  && py "$S/gen_closure.py" "$P" "$G/SpineOrb.lean" "$G/orb.tsv" "$G/cor.tsv" "$G/SpineClo.lean" "$G/clo.tsv" 5 \
  && py "$S/gen_six_spine.py" "$G/SixRead.lean" "$G/SpineClo.lean" "$G/SpineOrb.lean" "$G/SpineCor.lean" \
       "$G/SpineFrameCor.lean" "$G/Any3.lean" "$G/SixSpine.lean" "$G/sixspine.tsv"; } > "$G/six.out" 2>&1 \
  || { echo "FAIL the corollaries' generators"; tail -3 "$G/six.out"; ok=0; }
py "$S/gen_loops.py" "$O/LoopsChain.lean" > /dev/null || { echo "FAIL gen_loops.py"; ok=0; }
py "$S/gen_loops_orb.py" "$O/LoopsChain.lean" "$G/Loops.lean" "$G/loops.tsv" > /dev/null || { echo "FAIL gen_loops_orb.py"; ok=0; }
py "$S/gen_frames.py" "$D/SixSpine.lean" "$G" > /dev/null || { echo "FAIL gen_frames.py"; ok=0; }
py "$S/gen_twin.py" "$P" "$D/paths.tsv" "$G/SpineTwin.lean" "$G/twin.tsv" > /dev/null || { echo "FAIL gen_twin.py"; ok=0; }
py "$S/shell_over_var.py" "$L/native/NativeCubeShell.lean" "$O/NativeCubeShell.lean" || { echo "FAIL shell_over_var.py"; ok=0; }
py "$S/gen_shell.py" "$O/NativeCubeShell.lean" "$G/ShellBonds.lean" > /dev/null || { echo "FAIL gen_shell.py"; ok=0; }
for f in $GEN; do
  cmp -s "$G/$f.lean" "$D/$f.lean" || { echo "FAIL $f.lean: not what its generator writes"; ok=0; }
done
have=$(cd "$D" && ls *.lean | sed 's/\.lean$//' | LC_ALL=C sort | tr '\n' ' ')
want=$(printf '%s\n' $SRC $GEN | LC_ALL=C sort | tr '\n' ' ')
[ "$have" = "$want" ] || { echo "FAIL the .lean files of lemmas/ are $have, not $want"; ok=0; }
# 2. the form
py - "$D" "$L/prelude" <<'PY' || ok=0
import os, re, sys
d, pre = sys.argv[1], sys.argv[2]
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
files = sorted(f[:-5] for f in os.listdir(d) if f.endswith('.lean'))
known = set(files) | {f[:-5] for f in os.listdir(pre) if f.endswith('.lean')} | {'LoopsChain', 'NativeCubeShell'}
IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(.*)$', re.M)
pim = {f[:-5]: {m for i in IMPORT.findall(code(open(os.path.join(pre, f), encoding='utf-8').read())) for m in i.split()}
       for f in os.listdir(pre) if f.endswith('.lean')}
reads, grew = {'SixRead'}, True   # the files of prelude/ that import the kernel's theorems read over the lines
while grew:
    grew = False
    for m, i in pim.items():
        if m not in reads and i & reads: reads.add(m); grew = True
BAN = [r'\baxiom\b', r'\bopaque\b', r'\bunsafe\b', r'\bextern\b', r'\bimplemented_by\b', r'\bpartial\b',
       r'\binductive\b', r'\bstructure\b', r'\bclass\b', r'\binstance\b', r'\bEq\b', r'\bAnd\b', r'\bOr\b',
       r'\bExists\b', r'\bFalse\b', r'\bTrue\b', r'\bNat\b', r'\bClassical\b', r'\.rec\b', r'\.recOn\b',
       r'\.casesOn\b', r'\.brecOn\b', r'noConfusion', r'\bmatch\b', r'\bby\b', r'\bsorry\b', r'\bdecide\b',
       r'native_decide', r'∃', r'∧', r'∨', r'¬', r'=(?!>)(?<!:=)']
bad = 0
for f in files:
    t = open(os.path.join(d, f + '.lean'), encoding='utf-8').read()
    if not t.startswith('module\n\nprelude\n'): print(f'FAIL form {f}: not module, then prelude'); bad = 1
    c = code(t)
    for b in BAN:
        if re.search(b, c): print(f'FAIL form {f}: has {b}'); bad = 1
    for imp in IMPORT.findall(c):
        for m in imp.split():
            if m not in known: print(f'FAIL form {f}: imports {m}'); bad = 1
            elif m in reads: print(f'FAIL form {f}: imports {m}, which reads the kernel\'s theorems over the lines (SixRead)'); bad = 1
    defs = re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*def\s+(\S+) := (\S+)', c, re.M)
    if f in ('FrameCubes', 'FrameFifths'):
        if any(v != '@Kernel.' + n for n, v in defs): print(f'FAIL form {f}: a definition that is not a reading'); bad = 1
    elif re.search(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev)\b', c, re.M):
        print(f'FAIL form {f}: defines something'); bad = 1
print('form: module and prelude, no axiom, type, recursor, connective, equation or tactic, no import of the kernel\'s theorems read over the lines' if not bad else 'form: FAILED')
sys.exit(bad)
PY
# 3. Lean, in the order of the imports
build() {  # build DIR MODULE: Lean prints nothing but the lines of `#print axioms` that say no axiom
  LEAN_PATH="$P:$O" python3 -I -B "$L/leanmemo.py" "$O/$2.out" "$1" "$2" "$O/$2.olean" || { echo "FAIL lean $2"; head -5 "$O/$2.out"; ok=0; }
  grep -v "does not depend on any axioms" "$O/$2.out" | grep -q . && { echo "FAIL $2: Lean printed"; head -5 "$O/$2.out"; ok=0; }
}
for m in $ORDER; do
  case $m in
    ShellBonds) build "$O" NativeCubeShell ;;
  esac
  build "$D" "$m"
  if [ "$m" = Loops ]; then build "$O" LoopsChain; fi
done
# 4. the statements
LEAN_PATH="$P:$O" python3 -I -B "$L/leanmemo.py" "$O/same.out" "$L/axioms" SameLemmas || { echo "FAIL SameLemmas"; head -5 "$O/same.out"; ok=0; }
grep -qx 'SAME:830:830:37:37:0' "$O/same.out" || { echo "FAIL the statements: $(tail -1 "$O/same.out")"; grep '|' "$O/same.out" | head -5; ok=0; }
# 5. the audit
LEAN_PATH="$P:$O:$W/axioms" python3 -I -B "$L/leanmemo.py" "$O/audit.out" "$L/axioms" AuditLemmas \
  || { echo "FAIL the audit"; grep -E "AXIOM|RECURSOR|error" "$O/audit.out" | head -5; ok=0; }
c=$(grep -o "[0-9]* constants, no axiom" "$O/audit.out" | awk '{s += $1} END {print s + 0}')
[ "$c" -gt 0 ] || { echo "FAIL the audit: no constant audited"; ok=0; }
if [ $ok = 1 ]; then
  echo "counts: $(grep -c '^theorem' "$D/SixSpine.lean") kernel theorems as corollaries, each with its reading's statement; $(grep -c '^theorem' "$D/Loops.lean") loops; $(grep -c '^def' "$D/FrameCubes.lean") + $(grep -c '^def' "$D/FrameFifths.lean") at the frames; $(grep -c '^theorem' "$D/SpineTwin.lean") carried to the twin; $(grep -c '^theorem' "$D/ShellBonds.lean") bonds; $c constants audited, none depends on an axiom"
  echo "LEMMAS: ALL GOOD"
else echo "LEMMAS: FAILED"; exit 1; fi
