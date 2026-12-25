#!/bin/bash
# The check of prelude/: the prelude of eleven lines, what it gives, and the kernel's theorems read over it.
#   bash prelude/check.sh WORK      from the Lean folder; WORK: a folder where `bash check.sh WORK` has built the
#                                   command of the audits, WORK/axioms/AuditCmd.olean
# The Lean folder's check.sh runs it before native/, which imports its copies; alone, it needs Lean on the path.
# 1. The kernel over a variable sort of words: gen_kernel.py writes the fourteen modules of ternary/ but Prelude3 into
#    WORK/prelude, `tri` for `Word.tri`, with `{Word : Type}` and `{tri : Word → Word → Word → Word}` as variables,
#    and Lean builds them with that folder alone on its path (not ternary/, whose modules have the same names); each
#    `#print axioms` line of theirs, 830 in all, says that the theorem depends on no axiom.
# 2. The scan (axioms/ScanCmd.lean, axioms/ScanPrelude.lean): every theorem of those modules with its binders in order,
#    830 lines.
# 3. The generated files: gen_six.py writes RGRules, Orb3, TriB, TriC, Any3 and SixRead from the scan, and
#    gen_chains.py writes ENative, ENativeSix1 and ENativeSix2 from its ties written by name and chains.tsv; each file
#    is byte for byte what its generator writes. The .lean files of prelude/ are those and the five sources Prelude,
#    Base6, Places, Closing and Ties, and no other.
# 4. The form of every .lean file of prelude/: `module`, then `prelude`; it imports files of prelude/ and the kernel's
#    copies alone; outside its comments none of `axiom`, `opaque`, `unsafe`, `extern`, `implemented_by`, `partial`,
#    `inductive`, `structure`, `class`, `instance`, `Eq`, `And`, `Or`, `Exists`, `False`, `True`, `Nat`, `Classical`,
#    a recursor, `noConfusion`, `match`, `by`, `sorry`, `decide`, or the symbols of a connective or of an equation;
#    a `def` only in SixRead, each a reading `def N := @Tristar3.N Word ...` of the kernel's theorem of its name,
#    one for each of the 830; no other file defines anything (the closings of Closing are ties written out).
# 5. The lines: Prelude.lean writes the eleven lines as section variables and declares nothing; its six exchanges are
#    the closed ties [p q [q q q]] ~ [q q [q r q]], one at each pivot; the eleven are, word for word, the section
#    variables of SixRead and of the three files of chains.
# 6. Lean builds every file in the order of its imports with WORK/prelude alone on its path, and prints nothing but,
#    for each `#print axioms` line, that the theorem depends on no axiom.
# 7. The audit (axioms/AuditPrelude.lean, the command `#audit` of axioms/AuditCmd.lean): every constant of the copies,
#    of the prelude and of the files read over it depends on no axiom, and no theorem names a recursor; the modules
#    audited, read off Lean's output, are the fourteen copies and the fourteen files of prelude/.
# 8. The counts: one reading for each theorem of the kernel, and the theorems of Any3, of the closings, of the place
#    sets, of Ties (the exchanges at every word from the ties, and the ties back) and of the chains, each
#    against the number written below.
# The runs of Lean of 1, 2 and 6 are keyed as the Lean folder's check.sh keys its own, which passes its variables on.
# With KERNEL_LEAN_KEYS=1, or KERNEL_LEAN_REUSE set to the work folder of an earlier run made with keys, each writes
# beside its output (NAME.out in WORK/prelude) its key (NAME.out.key) and its exit code (NAME.out.rc). The key is the
# sha256 of: the version of Lean, the name of the output and of the .olean asked for, the bytes of the source, and for
# each module Lean reads for its imports (`lean --deps`, Lean's own resolution of them on the run's LEAN_PATH,
# WORK/prelude) outside Lean's own library, its path, the key of the run that wrote it, which covers in turn the
# modules that run imported, and the bytes of every file Lean wrote for it. A module of Lean's own library is in the
# version of Lean. No key when Lean cannot read the imports, a module is in neither place or its run has no key, a
# file cannot be read, or the first component of a module's name is found both in WORK/prelude and in Lean's library.
# With KERNEL_LEAN_REUSE, a run whose key is the key of the same run in that folder's prelude/ takes that run's output
# (the messages, the exit code and every file Lean wrote for it) and Lean is not run: Lean writes the same bytes for
# the same inputs. Without either variable nothing is keyed or reused. The audit, which imports WORK/axioms, always
# runs.
set -u
D=$(cd "$(dirname "$0")" && pwd); L=$(cd "$D/.." && pwd); W=${1:?usage: check.sh WORK}; ok=1
W=$(cd "$W" && pwd); P="$W/prelude"; rm -rf "$P"; mkdir -p "$P/gen"; export KERNEL_LEAN_WORK="$W"
[ -f "$W/axioms/AuditCmd.olean" ] || { echo "FAIL: $W/axioms has no built AuditCmd"; exit 1; }
KMODS="Q6 Q6Braid Q6Colour Q6Scale Q6Levels5 Q6Cubes Q6Frame5 Q6Rows Q6Hub Q6Meet9 Q6Merge Q6Quot Q6Tower Q6Turns"
SRC="Prelude Base6 Places Closing Ties"
SIX="RGRules Orb3 TriB TriC Any3 SixRead"
CHAINS="ENative ENativeSix1 ENativeSix2"
ORDER="Prelude RGRules Base6 Orb3 TriB TriC Any3 SixRead Places Closing Ties ENative ENativeSix1 ENativeSix2"
# axioms FILE: the output of Lean is one line per `#print axioms` line of SRC, each "does not depend on any axioms"
axioms() {
  local out=$1 src=$2 a o p
  a=$(grep -c "does not depend on any axioms" "$out"); o=$(grep -vc "does not depend on any axioms" "$out")
  p=$(grep -cE "^#print axioms" "$src")
  [ "$a" = "$p" ] && [ "$o" = 0 ]
}
R=${KERNEL_LEAN_REUSE:-}; K=${KERNEL_LEAN_KEYS:-}; [ -n "$R" ] && K=1; LEANID=""; PFX=""; LIBO=""
roots() (  # folder -> the first components of the module names Lean finds there, one a line, sorted, each once
  set -o pipefail
  cd "$1" && find . -mindepth 1 -maxdepth 1 \( -xtype d -o -name '*.olean' \) -printf '%f\n' | sed 's/\.olean$//' \
    | LC_ALL=C sort -u
)
if [ -n "$K" ]; then
  LEANID="$(lean --version 2>&1) $(lean --print-prefix 2>&1)"; PFX=$(lean --print-prefix 2> /dev/null)
  if [ -n "$PFX" ]; then LIBO=$(roots "$PFX/lib/lean") || LIBO=""; fi
fi
lkey() (  # folder of the source, source stem, output stem, .olean asked for (or nothing) -> the key of the run
  set -o pipefail
  src=$1; n=$2; o=$3; ol=$4
  [ -n "$LIBO" ] && r=$(roots "$P") || exit 1
  [ -z "$(printf '%s\n%s\n' "$LIBO" "$r" | LC_ALL=C sort | uniq -d)" ] || exit 1
  deps=$(cd "$src" && LEAN_PATH="$P" lean --deps "$n.lean" 2> /dev/null) || exit 1
  {
    printf 'prelude\0%s\0%s\0%s\0' "$LEANID" "prelude/$o.out" "${ol#"$W"/}"
    sha256sum < "$src/$n.lean" || exit 1
    while IFS= read -r p; do
      [ -n "$p" ] || continue
      case $p in "$PFX"/*) continue ;; "$P"/*.olean) ;; *) exit 1 ;; esac
      s=${p%.olean}
      [ -f "$s.out.key" ] && k=$(cat "$s.out.key") && [ -n "$k" ] || exit 1
      printf 'import\0%s\0%s\0' "${p#"$W"/}" "$k"
      for f in "$s".*; do case $f in *.lean|*.out|*.key|*.rc) ;; *) printf '%s\0' "${f#"$W"/}" ;; esac; done \
        | LC_ALL=C sort -z | (cd "$W" && xargs -0 -r sha256sum -z --) || exit 1
    done <<< "$deps"
  } | sha256sum | cut -c1-64
)
lrun() {  # folder of the source, source stem, output stem, .olean asked for (or nothing) -> Lean's exit code; Lean's
  # messages in WORK/prelude/OUTPUT.out
  local src=$1 n=$2 o=$3 ol=${4:-} k="" rc f
  rm -f "$P/$o.out.key" "$P/$o.out.rc"
  if [ -n "$K" ]; then k=$(lkey "$src" "$n" "$o" "$ol") || k=""; fi
  if [ -n "$R" ] && [ -n "$k" ] && [ -f "$R/prelude/$o.out" ] && [ -f "$R/prelude/$o.out.rc" ] \
    && [ "$(cat "$R/prelude/$o.out.key" 2> /dev/null)" = "$k" ]; then
    cp "$R/prelude/$o.out" "$P/$o.out"; rc=$(cat "$R/prelude/$o.out.rc")
    if [ -n "$ol" ]; then
      for f in "$R/prelude/$o".*; do case $f in *.build.key) cp "$f" "$P/" ;; *.lean|*.out|*.key|*.rc) ;; *) cp "$f" "$P/" ;; esac; done
    fi
  else
    LEAN_PATH="$P" python3 -I -B "$L/leanmemo.py" "$P/$o.out" "$src" "$n" ${ol:+"$ol"}; rc=$?
  fi
  if [ -n "$k" ]; then echo "$k" > "$P/$o.out.key"; echo "$rc" > "$P/$o.out.rc"; fi
  return "$rc"
}
# 1. the kernel over a variable sort of words
python3 -I -B "$D/gen_kernel.py" "$P" || { echo "FAIL gen_kernel.py"; ok=0; }
n=0
for m in $KMODS; do
  lrun "$P" "$m" "$m" "$m.olean" || { echo "FAIL lean $m"; head -5 "$P/$m.out"; ok=0; }
  axioms "$P/$m.out" "$P/$m.lean" || { echo "FAIL $m: an axiom, or Lean printed"; head -5 "$P/$m.out"; ok=0; }
  n=$((n + $(grep -c "does not depend on any axioms" "$P/$m.out")))
done
[ "$n" = 830 ] || { echo "FAIL the kernel over a variable sort: $n theorems with no axiom, not 830"; ok=0; }
# 2. the scan
lrun "$L/axioms" ScanCmd ScanCmd "$P/ScanCmd.olean" || { echo "FAIL lean ScanCmd"; head -5 "$P/ScanCmd.out"; ok=0; }
lrun "$L/axioms" ScanPrelude scan || { echo "FAIL the scan"; head -5 "$P/scan.out"; ok=0; }
grep '^ROW ' "$P/scan.out" | sed 's/^ROW //' > "$P/scan.txt"
[ "$(grep -vc '^ROW ' "$P/scan.out")" = 0 ] && [ "$(grep -c . "$P/scan.txt")" = 830 ] \
  || { echo "FAIL the scan: not 830 rows and nothing else"; ok=0; }
# 3. the generated files, and no other .lean file
python3 -I -B "$D/gen_six.py" "$P/scan.txt" "$P/gen" > "$P/gen_six.out" 2>&1 || { echo "FAIL gen_six.py"; tail -3 "$P/gen_six.out"; ok=0; }
python3 -I -B "$D/gen_chains.py" write "$P/gen" > "$P/gen_chains.out" 2>&1 || { echo "FAIL gen_chains.py"; tail -3 "$P/gen_chains.out"; ok=0; }
for f in $SIX $CHAINS; do
  cmp -s "$P/gen/$f.lean" "$D/$f.lean" || { echo "FAIL $f.lean: not what its generator writes"; ok=0; }
done
have=$(cd "$D" && ls *.lean | sed 's/\.lean$//' | LC_ALL=C sort | tr '\n' ' ')
want=$(printf '%s\n' $SRC $SIX $CHAINS | LC_ALL=C sort | tr '\n' ' ')
[ "$have" = "$want" ] || { echo "FAIL the .lean files of prelude/ are $have, not $want"; ok=0; }
# 4., 5. the form and the lines
python3 -I - "$D" "$KMODS" "$P/scan.txt" <<'PY' || ok=0
import os, re, sys
d, kmods, scan = sys.argv[1], sys.argv[2].split(), sys.argv[3]
bad = 0
def code(t):   # the text outside comments, read left to right as Lean reads it: a line comment `--` outside a block
    # comment runs to the end of its line, whatever it holds (a `/-` in it opens nothing); a block comment `/- -/` nests
    # (inside a block comment only `/-` and `-/` count, so `--/` closes it)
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
BAN = [r'\baxiom\b', r'\bopaque\b', r'\bunsafe\b', r'\bextern\b', r'\bimplemented_by\b', r'\bpartial\b',
       r'\binductive\b', r'\bstructure\b', r'\bclass\b', r'\binstance\b', r'\bEq\b', r'\bAnd\b', r'\bOr\b',
       r'\bExists\b', r'\bFalse\b', r'\bTrue\b', r'\bNat\b', r'\bClassical\b', r'\.rec\b', r'\.recOn\b',
       r'\.casesOn\b', r'\.brecOn\b', r'noConfusion', r'\bmatch\b', r'\bby\b', r'\bsorry\b', r'\bdecide\b',
       r'native_decide', r'∃', r'∧', r'∨', r'¬', r'=(?!>)(?<!:=)']
for f in files:
    t = open(os.path.join(d, f + '.lean'), encoding='utf-8').read()
    if not t.startswith('module\n\nprelude\n'): print(f'FAIL form {f}: not module, then prelude'); bad = 1
    c = code(t)
    for b in BAN:
        if re.search(b, c): print(f'FAIL form {f}: has {b}'); bad = 1
    for imp in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(.*)$', c, re.M):
        for m in imp.split():
            if m not in files and m not in kmods: print(f'FAIL form {f}: imports {m}, no file of prelude/ or copy of the kernel'); bad = 1
    defs = re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*def\s+(\S+)', c, re.M)
    if f == 'SixRead':
        thms = [r.split('|')[1] for r in open(scan, encoding='utf-8').read().split('\n') if r]
        reads = re.findall(r'^def (\S+) := @Tristar3\.(\S+) Word ', c, re.M)
        if len(reads) != len(defs) or any(a != b for a, b in reads):
            print('FAIL form SixRead: a definition that is not the reading of the kernel\'s theorem of its name'); bad = 1
        if sorted('Tristar3.' + a for a, _ in reads) != sorted(thms):
            print(f'FAIL form SixRead: {len(reads)} readings, not one for each of the {len(thms)} theorems of the kernel'); bad = 1
    elif defs: print(f'FAIL form {f}: defines {defs}'); bad = 1
# the lines
def block(t, start):   # the lines of the variable block from `start` to the first blank line, outside comments
    t = t.split(start, 1)[1].split('\n\n', 1)[0]
    t = code(t)
    return [re.sub(r'\s+', ' ', l).strip() for l in re.findall(r'\(\w+ : (?:∀|K )[^\n]*\)', t)]
pre = open(os.path.join(d, 'Prelude.lean'), encoding='utf-8').read()
pc = code(pre)
if re.search(r'^\s*(theorem|def|abbrev|lemma|example)\b', pc, re.M): print('FAIL lines: Prelude.lean declares something'); bad = 1
lines = block(pre, 'section TriStar\n')
names = [re.match(r'\((\w+) :', l).group(1) for l in lines]
if names != ['carry', 'pullF', 'pullB', 'eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT', 'meet', 'nest']:
    print(f'FAIL lines: the lines of Prelude.lean are {names}'); bad = 1
# the exchanges: each one closed tie at its pivot, [p q [q q q]] ~ [q q [q r q]]; at every word they are theorems (Ties)
ties = [f'(e{p}{q}{r} : K (tri {p} {q} (tri {q} {q} {q})) (tri {q} {q} (tri {q} {r} {q})))'
        for p, q, r in ('BTF', 'FTB', 'TFB', 'BFT', 'TBF', 'FBT')]
if lines[3:9] != ties: print('FAIL lines: the exchanges of Prelude.lean are not the six closed ties at the pivots'); bad = 1
eleven = lines
if block(open(os.path.join(d, 'SixRead.lean'), encoding='utf-8').read(), 'section TriStar\n') != eleven:
    print('FAIL lines: the section variables of SixRead are not the eleven lines of Prelude.lean'); bad = 1
for f in ('ENative', 'ENativeSix1', 'ENativeSix2'):
    t = open(os.path.join(d, f + '.lean'), encoding='utf-8').read()
    if block(t, 'section Lines\n') != eleven:
        print(f'FAIL lines: the section variables of {f} are not the eleven lines of Prelude.lean'); bad = 1
if not bad: print('form: every file module and prelude; the eleven lines in Prelude.lean, the exchanges closed ties, the eleven '
                  'word for word in SixRead and in the chains')
sys.exit(bad)
PY
# 6. Lean, in the order of the imports, the work folder alone on its path
for m in $ORDER; do
  lrun "$D" "$m" "$m" "$P/$m.olean" || { echo "FAIL lean $m"; head -5 "$P/$m.out"; ok=0; }
  axioms "$P/$m.out" "$D/$m.lean" || { echo "FAIL $m: an axiom, or Lean printed"; head -5 "$P/$m.out"; ok=0; }
done
# 7. the audit
LEAN_PATH="$P:$W/axioms" python3 -I -B "$L/leanmemo.py" "$P/audit.out" "$L/axioms" AuditPrelude \
  || { echo "FAIL the audit"; grep -E "AXIOM|RECURSOR|error" "$P/audit.out" | head -5; ok=0; }
[ "$(grep -c "constants, no axiom, no recursor named by a theorem" "$P/audit.out")" = 3 ] \
  || { echo "FAIL the audit: not three groups audited"; ok=0; }
python3 -I - "$P/audit.out" "$KMODS $ORDER" <<'PY' || { echo "FAIL the audit: the modules audited are not the copies and the files of prelude/"; ok=0; }
import re, sys
got = set()
for m in re.findall(r'audit \[([^\]]*)\]: \d+ constants, no axiom, no recursor named by a theorem', open(sys.argv[1]).read()):
    got |= set(m.replace(',', ' ').split())
sys.exit(0 if got == set(sys.argv[2].split()) else 1)
PY
c=$(grep -o "[0-9]* constants, no axiom" "$P/audit.out" | awk '{s += $1} END {print s + 0}')
# 8. the counts
cnt() { grep -cE "^$2 " "$D/$1.lean"; }
r=$(cnt SixRead def); a=$(cnt Any3 theorem); cl=$(cnt Closing theorem); pl=$(cnt Places theorem)
ti=$(cnt Ties theorem)
ch=$(( $(cnt ENative theorem) + $(cnt ENativeSix1 theorem) + $(cnt ENativeSix2 theorem) ))
[ "$r $a $cl $pl $ti $ch" = "830 54 3 5 12 679" ] || { echo "FAIL the counts: $r $a $cl $pl $ti $ch, not 830 54 3 5 12 679"; ok=0; }
if [ $ok = 1 ]; then
  echo "counts: the kernel's $r theorems read over the eleven lines, Any3 $a, the closings at a letter's cube $cl, the place sets $pl, the exchanges at every word from the ties and back $ti, the chains $ch; $c constants audited, none depends on an axiom"
  echo "PRELUDE: ALL GOOD"
else echo "PRELUDE: FAILED"; exit 1; fi
