#!/bin/bash
# The check of native/: the files are those of the lists below and no other, each states congruences and derived rules, Lean builds
# them on the kernel's modules written over a variable sort of words and a variable act (prelude/check.sh writes them
# into WORK/prelude; every file of native/ declares the same two variables and names no constant of the kernel's word),
# and no theorem depends on an axiom: by the `#print axioms` lines of the files Axioms*.lean,
# and by the audit of every constant of every module (the command `#audit` of ../axioms/AuditCmd.lean). Then the
# readings over the lines: the files Lines*.lean, built on the modules above and prelude/'s, each `def` a reading
# `def N := [fun ... =>] @Tristar3.N' ...` of the theorem of its name, none depends on an axiom (AxiomsLines.lean), and in
# each the eleven lines word for word.
#   bash native/check.sh WORK      from the Lean folder; WORK: a folder where `bash check.sh WORK` has run, the
#                                  kernel's modules over a variable sort built in WORK/prelude
# The Lean folder's check.sh runs it after prelude/check.sh; alone, it needs Lean on the path.
set -u
D=$(cd "$(dirname "$0")" && pwd); W=${1:?usage: check.sh WORK}; ok=1
[ -f "$W/prelude/Q6Merge.olean" ] || { echo "FAIL: $W/prelude has no built kernel over a variable sort"; exit 1; }
[ -f "$W/axioms/AuditCmd.olean" ] || { echo "FAIL: $W/axioms has no built AuditCmd"; exit 1; }
mkdir -p "$W/native"; W=$(cd "$W" && pwd); L=$(cd "$D/.." && pwd); export KERNEL_LEAN_WORK="$W"
lm() {  # LEAN_PATH, output, folder of the source, source stem, [.olean]: Lean run by ../leanmemo.py
  LEAN_PATH="$1" python3 -I -B "$L/leanmemo.py" "$2" "$3" "$4" ${5:+"$5"}
}
# the files of native/: the theorems, in the order of their imports, the readings over the lines, the prints of axioms
NATIVE="NativeNesting NativeSteps NativeMerge NativeReadback NativeScale NativeLoads NativePeriod NativeFrame7
  NativeSelfSim NativeOneAction NativeSelfPlace NativeBraidLaw NativeBraidMerge NativeShellFold NativeShellWalk
  NativeEmerge NativeShellLaw NativeMergeCycle NativeFarClauses NativeListings NativeCubeShell NativeJ NativeCubes
  NativeTwin NativeTwinMirror NativeCycle NativeCycleMirror NativeCollapse NativeCollapseWords NativeCollapseContexts
  NativeFloor NativeOneThree"
LINES="LinesLaws LinesEmerge LinesFrame7 LinesLoads LinesOneAction LinesReadback LinesScale LinesSelfPlace
  LinesShellFold LinesShellWalk LinesSteps LinesCollapse LinesCollapseContexts LinesCollapseWords
  LinesCubes LinesCycle LinesCycleMirror LinesFloor LinesOneThree"
AX="Axioms AxiomsPort AxiomsCycle AxiomsCarry AxiomsPairs AxiomsCollapse AxiomsFloor"
have=$(cd "$D" && ls *.lean | sed 's/\.lean$//' | LC_ALL=C sort | tr '\n' ' ')
want=$(printf '%s\n' $NATIVE $LINES $AX AxiomsLines | LC_ALL=C sort | tr '\n' ' ')
[ "$have" = "$want" ] || { echo "FAIL the .lean files of native/ are $have, not $want"; ok=0; }
python3 -I - "$D"/Native*.lean "$D"/Lines*.lean <<'PY' || ok=0
import re, sys
bad = 0
for f in sys.argv[1:]:
    t = open(f, encoding='utf-8').read()
    if not t.startswith('module\n\nprelude\n'): print('FAIL form', f, 'is not module and prelude'); bad = 1
    code = re.sub(r'/-.*?-/', '', t, flags=re.S)
    reading = f.rsplit('/', 1)[-1].startswith('Lines')
    if reading:
        # a `def` only as a reading of the theorem of its name
        for line in re.findall(r'^def .*$', code, flags=re.M):
            m = re.fullmatch(r"def ([\w.']+) := (?:fun [^@]*? => )?@Tristar3\.([\w.']+) .*", line)
            if not m or not re.fullmatch(re.escape(m.group(2)) + r'(_[TFB]+)?', m.group(1)):
                print('FAIL form', f, 'has a def that is no reading:', line[:80]); bad = 1
        n = len(re.findall(r'^def ', code, flags=re.M)); print(f.rsplit('/', 1)[-1], n, 'readings')
    for tok in ((r'\bdef\b',) if not reading else ()) + (r'\binductive\b', r'\bstructure\b', r'\baxiom\b', r'\bopaque\b', r'\bEq\b', r'\bAnd\b', r'\bOr\b',
                r'\bExists\b', r'\bFalse\b', r'\bTrue\b', r'\.rec\b', r'noConfusion', r'\bmatch\b', r'\bsorry\b', r'\bby\b',
                r'\bprivate\b', r'\bprotected\b', r'\b(?:theorem|def|abbrev|namespace)\s+(?:[^\s.]+\.)*_', r'«',
                r'\bWord\.', r'\bPrelude3\b',
                r'∃', r'∧', r'∨', r'¬', r'=(?!>)(?<!:=)'):
        if re.search(tok, code): print('FAIL form', f, 'has', tok); bad = 1
    if not reading: n = len(re.findall(r'^theorem ', code, flags=re.M)); print(f.rsplit('/', 1)[-1], n, 'theorems')
sys.exit(bad)
PY
for m in $NATIVE; do
  lm "$W/native:$W/prelude" "$W/native/$m.out" "$D" "$m" "$W/native/$m.olean" \
    || { echo "FAIL lean $m"; head -5 "$W/native/$m.out"; ok=0; }
  [ -s "$W/native/$m.out" ] && { echo "FAIL $m: Lean printed"; head -5 "$W/native/$m.out"; ok=0; }
done
# the readings over the lines, built on the theorems above
for f in $LINES; do
  lm "$W/native:$W/prelude" "$W/native/$f.out" "$D" "$f" "$W/native/$f.olean" \
    || { echo "FAIL lean $f"; head -5 "$W/native/$f.out"; ok=0; }
  [ -s "$W/native/$f.out" ] && { echo "FAIL $f: Lean printed"; head -5 "$W/native/$f.out"; ok=0; }
done
lm "$W/native:$W/prelude" "$W/native/axioms_lines.out" "$D" AxiomsLines || ok=0
n=$(grep -c "does not depend on any axioms" "$W/native/axioms_lines.out")
t=$(grep -c "^#print axioms" "$D/AxiomsLines.lean")
m=$(grep -vc "does not depend on any axioms" "$W/native/axioms_lines.out")
[ "$n" = "$t" ] && [ "$m" = 0 ] || { echo "FAIL axioms of the readings"; grep -v "does not depend on any axioms" "$W/native/axioms_lines.out" | head -5; ok=0; }
echo "readings over the lines: $(cat "$D"/Lines*.lean | grep -c '^def ') in $(printf '%s\n' $LINES | grep -vxc LinesLaws) files; $n of $t constants depend on no axiom"
for x in $AX; do lm "$W/native:$W/prelude" "$W/native/$x.axioms.out" "$D" "$x" || ok=0; done
for x in $AX; do cat "$W/native/$x.axioms.out"; done > "$W/native/axioms.out"
n=$(grep -c "does not depend on any axioms" "$W/native/axioms.out")
t=$(for x in $AX; do cat "$D/$x.lean"; done | grep -c "^#print axioms")
m=$(grep -vc "does not depend on any axioms" "$W/native/axioms.out")
echo "axioms: $n of $t theorems depend on no axiom"
[ "$n" = "$t" ] && [ "$m" = 0 ] || { echo "FAIL axioms"; grep -v "does not depend on any axioms" "$W/native/axioms.out" | head -5; ok=0; }
# the audit, on Lean's environment: every constant of every module of native/ depends on no axiom, and no theorem names
# a recursor (a Lean file written into WORK/native-audit, on no tree's path)
A="$W/native-audit"; rm -rf "$A"; mkdir -p "$A"
{ echo module; echo; echo "import AuditCmd"; for m in $NATIVE $LINES; do echo "import all $m"; done; echo
  for m in $NATIVE $LINES; do echo "#audit $m"; done; } > "$A/AuditNative.lean"
lm "$W/native:$W/prelude:$W/axioms" "$A/audit.out" "$A" AuditNative \
  || { echo "FAIL the audit"; grep -E "AXIOM|RECURSOR|error" "$A/audit.out" | head -5; ok=0; }
a=$(grep -c "constants, no axiom, no recursor named by a theorem" "$A/audit.out")
[ "$a" = "$(printf '%s\n' $NATIVE $LINES | grep -c .)" ] || { echo "FAIL the audit: $a modules audited"; ok=0; }
grep -qE "AXIOM|RECURSOR|error" "$A/audit.out" && { echo "FAIL the audit"; ok=0; }
echo "audit: $(grep -o "[0-9]* constants, no axiom" "$A/audit.out" | awk '{s += $1} END {print s + 0}') constants of native/, none depends on an axiom, no theorem names a recursor"
# the lines of the readings, last, so that a failure shows in the tail check.sh prints: in every file Lines<M>.lean the
# section variables are the eleven lines (carry, pullF, pullB, the six exchanges, the meet, nest; of them
# prelude/Nine.lean writes carry, pullF, pullB, three exchanges and nest, and prelude/Exchanges.lean proves the meet
# and the three other exchanges over its nine lines), word for word, after its signature, as prelude/check.sh reads SixRead's; no other `variable` is written; and a reading's own binders are word
# variables and premise names, with no type but `Word` written. A premise name takes the type of the native theorem's
# premise at its place, which this step does not read: the whitelist reads every premise off Lean's types
python3 -I - "$D/../prelude/Nine.lean" "$D"/Lines*.lean <<'PY' || ok=0
import re, sys
def code(t):   # the text outside comments, as prelude/check.sh reads it: `--` to the end of the line, `/- -/` nested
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
def section(t, start):   # the variable block from `start` to the first blank line, outside comments
    return code(t.split(start, 1)[1].split('\n\n', 1)[0]) if start in t else ''
def block(t, start):     # its signature line and its lines
    b = section(t, start)
    sig = [re.sub(r'\s+', ' ', l).strip() for l in re.findall(r'^variable \{Word : Type\}.*$', b, re.M)]
    return sig, [re.sub(r'\s+', ' ', l).strip() for l in re.findall(r'\(\w+ : (?:∀|K )[^\n]*\)', b)]
pre = open(sys.argv[1], encoding='utf-8').read()
sig, lines = block(pre, 'section TriStar\n')
names = [re.match(r'\((\w+) :', l).group(1) for l in lines]
# the eleven: carry, pullF, pullB of Nine.lean, the six exchanges in the order eBTF eFTB eTFB eBFT eTBF eFBT, the
# meet and nest of Nine.lean (the meet and the three exchanges it does not write are theorems of
# prelude/Exchanges.lean, which prelude/check.sh reads)
def tie(p, q, r): return f'(e{p}{q}{r} : K (tri {p} {q} (tri {q} {q} {q})) (tri {q} {q} (tri {q} {r} {q})))'
MEET = '(meet : ∀ a b c : Word, K a c → K b c → K a b)'
eleven = lines[:3] + [tie(*e) for e in ('BTF', 'FTB', 'TFB', 'BFT', 'TBF', 'FBT')] + [MEET] + lines[8:]
nv = len(re.findall(r'^variable\b', section(pre, 'section TriStar\n'), re.M))
bad = 0
if len(sig) != 1 or names != ['carry', 'pullF', 'pullB', 'eTFB', 'eTBF', 'eFBT', 'sym', 'trans', 'nest'] \
        or lines[3:6] != [tie(*e) for e in ('TFB', 'TBF', 'FBT')]:
    print('FAIL lines: prelude/Nine.lean has not its signature and nine lines'); bad = 1
BIND = re.compile(r"\{[\w']+ : Word\}|\([\w']+ : Word\)|[\w']+")
n = 0
for f in sys.argv[2:]:
    name = f.rsplit('/', 1)[-1]
    if name == 'LinesLaws.lean': continue
    t = open(f, encoding='utf-8').read(); c = code(t); n += 1
    if block(t, 'section Lines\n') != (sig, eleven):
        print(f'FAIL lines native/{name}: the section variables are not the eleven lines, after its signature'); bad = 1
    if len(re.findall(r'^variable\b', c, re.M)) != nv:
        print(f'FAIL lines native/{name}: a variable outside the block of the lines'); bad = 1
    for line in re.findall(r'^def .*$', c, re.M):
        m = re.fullmatch(r"def [\w.']+ := (?:fun ([^@]*?) => )?@.*", line)
        bs = (m.group(1) or '') if m else None
        if bs is None or ' '.join(BIND.findall(bs)) != bs.strip():
            print(f'FAIL lines native/{name}: a reading binds a type other than Word: {line[:80]}'); bad = 1
if not bad:
    print(f'lines: the {n} files of readings over the eleven lines (of the nine of prelude/Nine.lean and the meet and '
          'three exchanges of prelude/Exchanges.lean), word for word, and no binder '
          'of the readings written with a type other than Word')
sys.exit(bad)
PY
[ $ok = 1 ] && echo "NATIVE: ALL GOOD" || { echo "NATIVE: FAILED"; exit 1; }
