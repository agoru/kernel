#!/bin/bash
# The check of lemmas/: the general lemmas over the rules of the prelude that name no letter, and their corollaries.
#   bash lemmas/check.sh WORK      from the Lean folder; WORK: a folder where `bash check.sh WORK` has built the command
#                                  of the audits (WORK/axioms/AuditCmd.olean) and `prelude/check.sh` the prelude's
#                                  modules (WORK/prelude)
# The Lean folder's check.sh runs it after prelude/; alone, it needs Lean on the path.
# Core, Frame and Rules are the spine of the article's general and turn rules, over the six letter-free lines of the
# prelude; the other files are over the letter-free lines of the eleven.
# 1. The files: the .lean files of lemmas/ are the sixteen of ORDER below, and no other.
# 2. The form of every .lean file of lemmas/: `module`, then `prelude`; it imports files of lemmas/ and of prelude/
#    alone, and no file of prelude/ that imports SixRead, itself or through the files of
#    prelude/ it imports (so no lemma reaches a theorem of the kernel read over the lines); outside its comments none of `axiom`, `opaque`, `unsafe`, `extern`,
#    `implemented_by`, `partial`, `inductive`, `structure`, `class`, `instance`, `Eq`, `And`, `Or`, `Exists`, `False`,
#    `True`, `Nat`, `Classical`, a recursor, `noConfusion`, `match`, `by`, `sorry`, `decide`, `private`, `protected`, a declared name with a component that begins with `_`, a name quoted in `«»`, or the symbols of a
#    connective or of an equation; a `def` only in FrameCubes and FrameFifths, each the reading of a corollary at the
#    frame.
# 3. Lean builds every file in the order of its imports with WORK/prelude and WORK/lemmas alone on its path, and prints
#    nothing but, for each `#print axioms` line, that the constant depends on no axiom.
# 4. The statements (../axioms/SameLemmas.lean): each corollary of SixSpine has the statement of the kernel's theorem
#    of its name read over the lines in SixRead, the letters and the lines each takes included, binder names and kinds
#    included.
# 5. The audit (../axioms/AuditLemmas.lean, the command `#audit` of ../axioms/AuditCmd.lean): every constant of the
#    modules of lemmas/ depends on no axiom, and no theorem names a recursor.
set -u
D=$(cd "$(dirname "$0")" && pwd); L=$(cd "$D/.." && pwd); W=${1:?usage: check.sh WORK}; ok=1
W=$(cd "$W" && pwd); P="$W/prelude"; O="$W/lemmas"; rm -rf "$O"; mkdir -p "$O"; export KERNEL_LEAN_WORK="$W"
[ -f "$W/axioms/AuditCmd.olean" ] || { echo "FAIL: $W/axioms has no built AuditCmd"; exit 1; }
[ -f "$P/SixRead.olean" ] || { echo "FAIL: $P has no built prelude"; exit 1; }
# the files of lemmas/, in the order of their imports
ORDER="Core Frame Rules Spine SpineSix SpinePow SpineShift SpineFrames SpineCentre SpineTurns SpineMirror SpinePad SixSpine FrameCubes FrameFifths SpineTwin"
py() { python3 -I -B "$@"; }
# 1. the files
have=$(cd "$D" && ls *.lean | sed 's/\.lean$//' | LC_ALL=C sort | tr '\n' ' ')
want=$(printf '%s\n' $ORDER | LC_ALL=C sort | tr '\n' ' ')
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
known = set(files) | {f[:-5] for f in os.listdir(pre) if f.endswith('.lean')}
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
       r'\bprivate\b', r'\bprotected\b', r'\b(?:theorem|def|abbrev|namespace)\s+(?:[^\s.]+\.)*_', r'«',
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
  build "$D" "$m"
done
# 4. the statements
LEAN_PATH="$P:$O" python3 -I -B "$L/leanmemo.py" "$O/same.out" "$L/axioms" SameLemmas || { echo "FAIL SameLemmas"; head -5 "$O/same.out"; ok=0; }
n=$(grep -c '^theorem' "$D/SixSpine.lean")
[ "$n" -gt 0 ] && grep -qx "SAME:$n:$n:0" "$O/same.out" || { echo "FAIL the statements: $(tail -1 "$O/same.out")"; grep '|' "$O/same.out" | head -5; ok=0; }
# 5. the audit
LEAN_PATH="$P:$O:$W/axioms" python3 -I -B "$L/leanmemo.py" "$O/audit.out" "$L/axioms" AuditLemmas \
  || { echo "FAIL the audit"; grep -E "AXIOM|RECURSOR|error" "$O/audit.out" | head -5; ok=0; }
c=$(grep -o "[0-9]* constants, no axiom" "$O/audit.out" | awk '{s += $1} END {print s + 0}')
[ "$c" -gt 0 ] || { echo "FAIL the audit: no constant audited"; ok=0; }
if [ $ok = 1 ]; then
  echo "counts: $n kernel theorems as corollaries, each with its reading's statement; $(grep -c '^def' "$D/FrameCubes.lean") + $(grep -c '^def' "$D/FrameFifths.lean") at the frames; $(grep -c '^theorem' "$D/SpineTwin.lean") carried to the twin; $c constants audited, none depends on an axiom"
  echo "LEMMAS: ALL GOOD"
else echo "LEMMAS: FAILED"; exit 1; fi
