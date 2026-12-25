#!/bin/bash
# The check of native/: the files are what gen.py, gencarry.py, gen_pairs.py, gen_port.py, gen_cycle.py,
# gen_collapse.py and gen_floor.py write, each is in the kernel's form,
# every rule that gencarry.py's sections assume is a Horn clause of R as the kernel's reader reads one, Lean builds them
# on the kernel's modules written over a variable sort of words and a variable act (prelude/check.sh writes them into
# WORK/prelude; every file of native/ declares the same two variables, oversort.py, and names no constant of the
# kernel's word), and no theorem depends on an axiom. Then the readings over the lines: the scan of the built theorems
# (axioms/ScanForms.lean, axioms/ScanNative.lean, 3004 rows and nothing else), the files LinesLaws.lean and Lines*.lean
# byte for byte what gen_read.py writes from it, built on the modules above and prelude/'s, each `def` a reading
# `def N := [fun ... =>] @Tristar3.N' ...` of the theorem of its name, and none depends on an axiom (AxiomsLines.lean).
#   bash native/check.sh WORK      from the Lean folder; WORK: a folder where `bash check.sh WORK` has run, the
#                                  kernel's modules over a variable sort built in WORK/prelude
# The Lean folder's check.sh runs it after prelude/check.sh; alone, it needs Lean on the path.
set -u
D=$(cd "$(dirname "$0")" && pwd); W=${1:?usage: check.sh WORK}; ok=1
[ -f "$W/prelude/Q6Merge.olean" ] || { echo "FAIL: $W/prelude has no built kernel over a variable sort"; exit 1; }
mkdir -p "$W/native"; W=$(cd "$W" && pwd); L=$(cd "$D/.." && pwd); export KERNEL_LEAN_WORK="$W"
lm() {  # LEAN_PATH, output, folder of the source, source stem, [.olean]: Lean run by ../leanmemo.py
  LEAN_PATH="$1" python3 -I -B "$L/leanmemo.py" "$2" "$3" "$4" ${5:+"$5"}
}
python3 -I -B "$D/gen.py" --check || ok=0
python3 -I -B "$D/gencarry.py" --check || ok=0
python3 -I -B "$D/gen_pairs.py" --check || ok=0
python3 -I -B "$D/gen_port.py" --check || ok=0
python3 -I -B "$D/gen_cycle.py" --check || ok=0
python3 -I -B "$D/gen_collapse.py" --check || ok=0
python3 -I -B "$D/gen_floor.py" --check || ok=0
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
                r'\bWord\.', r'\bPrelude3\b',
                r'∃', r'∧', r'∨', r'¬', r'=(?!>)(?<!:=)'):
        if re.search(tok, code): print('FAIL form', f, 'has', tok); bad = 1
    if not reading: n = len(re.findall(r'^theorem ', code, flags=re.M)); print(f.rsplit('/', 1)[-1], n, 'theorems')
sys.exit(bad)
PY
for m in NativeSteps NativeMerge NativeReadback NativeScale \
    NativeLoads NativePeriod NativeFrame7 NativeSelfSim NativeCubeShell \
    NativeJ NativeCubes NativeTwin NativeTwinMirror NativeCycle NativeCycleMirror \
    NativeOneAction NativeSelfPlace NativeOutNest NativeNestOne NativeBraidLaw NativeBraidMerge \
    NativeShellFold NativeShellWalk NativeEmerge NativeShellLaw \
    NativeMergeCycle NativeCollapse NativeCollapseWords NativeCollapseContexts \
    NativeFloor NativeOneThree; do
  lm "$W/native:$W/prelude" "$W/native/$m.out" "$D" "$m" "$W/native/$m.olean" \
    || { echo "FAIL lean $m"; head -5 "$W/native/$m.out"; ok=0; }
  [ -s "$W/native/$m.out" ] && { echo "FAIL $m: Lean printed"; head -5 "$W/native/$m.out"; ok=0; }
done
# the readings over the lines: the scan of the theorems built above, the files gen_read.py writes from it, their build
S="$W/native/scan"; rm -rf "$S"; mkdir -p "$S"
lm "$W/prelude" "$S/ScanForms.out" "$L/axioms" ScanForms "$S/ScanForms.olean" \
  || { echo "FAIL lean ScanForms"; head -5 "$S/ScanForms.out"; ok=0; }
lm "$S:$W/native:$W/prelude" "$S/scan.out" "$L/axioms" ScanNative \
  || { echo "FAIL the scan"; head -5 "$S/scan.out"; ok=0; }
[ "$(grep -vc '^ROW' "$S/scan.out")" = 0 ] && [ "$(grep -c '^ROW' "$S/scan.out")" = 3004 ] \
  || { echo "FAIL the scan: not 3004 rows and nothing else"; ok=0; }
python3 -I -B "$D/gen_read.py" "$S/scan.out" --check > "$S/gen_read.out" 2>&1 || { cat "$S/gen_read.out"; ok=0; }
for f in LinesLaws $(cd "$D" && ls Lines*.lean | sed 's/\.lean$//' | grep -vx LinesLaws); do
  lm "$W/native:$W/prelude" "$W/native/$f.out" "$D" "$f" "$W/native/$f.olean" \
    || { echo "FAIL lean $f"; head -5 "$W/native/$f.out"; ok=0; }
  [ -s "$W/native/$f.out" ] && { echo "FAIL $f: Lean printed"; head -5 "$W/native/$f.out"; ok=0; }
done
lm "$W/native:$W/prelude" "$W/native/axioms_lines.out" "$D" AxiomsLines || ok=0
n=$(grep -c "does not depend on any axioms" "$W/native/axioms_lines.out")
t=$(grep -c "^#print axioms" "$D/AxiomsLines.lean")
m=$(grep -vc "does not depend on any axioms" "$W/native/axioms_lines.out")
[ "$n" = "$t" ] && [ "$m" = 0 ] || { echo "FAIL axioms of the readings"; grep -v "does not depend on any axioms" "$W/native/axioms_lines.out" | head -5; ok=0; }
echo "readings over the lines: $(sed -n 's/^readings: //p' "$S/gen_read.out"); $n of $t constants depend on no axiom"
AX="Axioms AxiomsCarry AxiomsPairs AxiomsPort AxiomsCycle AxiomsCollapse AxiomsFloor"
for x in $AX; do lm "$W/native:$W/prelude" "$W/native/$x.axioms.out" "$D" "$x" || ok=0; done
for x in $AX; do cat "$W/native/$x.axioms.out"; done > "$W/native/axioms.out"
n=$(grep -c "does not depend on any axioms" "$W/native/axioms.out")
t=$(cat "$D/Axioms.lean" "$D/AxiomsCarry.lean" "$D/AxiomsPairs.lean" "$D/AxiomsPort.lean" "$D/AxiomsCycle.lean" "$D/AxiomsCollapse.lean" "$D/AxiomsFloor.lean" | grep -c "^#print axioms")
m=$(grep -vc "does not depend on any axioms" "$W/native/axioms.out")
echo "axioms: $n of $t theorems depend on no axiom"
[ "$n" = "$t" ] && [ "$m" = 0 ] || { echo "FAIL axioms"; grep -v "does not depend on any axioms" "$W/native/axioms.out" | head -5; ok=0; }
# the lines of the readings, last, so that a failure shows in the tail check.sh prints: in every file Lines<M>.lean the
# section variables are the eleven lines of prelude/Prelude.lean, word for word, after its
# signature, as prelude/check.sh reads SixRead's; no other `variable` is written; and a reading's own binders are word
# variables and premise names, with no type but `Word` written. A premise name takes the type of the native theorem's
# premise at its place, which this step does not read: that each is a tie is what gen_read.py selects (`is_tie`), and
# the comparison with its output above pins it; no step reads it off Lean's types
python3 -I - "$D/../prelude/Prelude.lean" "$D"/Lines*.lean <<'PY' || ok=0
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
eleven = lines
names = [re.match(r'\((\w+) :', l).group(1) for l in eleven]
nv = len(re.findall(r'^variable\b', section(pre, 'section TriStar\n'), re.M))
bad = 0
if len(sig) != 1 or names != ['carry', 'pullF', 'pullB', 'eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT', 'meet', 'nest']:
    print('FAIL lines: prelude/Prelude.lean has not its signature and eleven lines'); bad = 1
BIND = re.compile(r"\{[\w']+ : Word\}|\([\w']+ : Word\)|[\w']+")
n = 0
for f in sys.argv[2:]:
    name = f.rsplit('/', 1)[-1]
    if name == 'LinesLaws.lean': continue
    t = open(f, encoding='utf-8').read(); c = code(t); n += 1
    if block(t, 'section Lines\n') != (sig, eleven):
        print(f'FAIL lines native/{name}: the section variables are not the eleven lines of prelude/Prelude.lean, after '
              'its signature'); bad = 1
    if len(re.findall(r'^variable\b', c, re.M)) != nv:
        print(f'FAIL lines native/{name}: a variable outside the block of the lines'); bad = 1
    for line in re.findall(r'^def .*$', c, re.M):
        m = re.fullmatch(r"def [\w.']+ := (?:fun ([^@]*?) => )?@.*", line)
        bs = (m.group(1) or '') if m else None
        if bs is None or ' '.join(BIND.findall(bs)) != bs.strip():
            print(f'FAIL lines native/{name}: a reading binds a type other than Word: {line[:80]}'); bad = 1
if not bad:
    print(f'lines: the {n} files of readings over the eleven lines of prelude/Prelude.lean, word for word, and no binder '
          'of the readings written with a type other than Word')
sys.exit(bad)
PY
[ $ok = 1 ] && echo "NATIVE: ALL GOOD" || { echo "NATIVE: FAILED"; exit 1; }
