#!/bin/bash
# The check of prelude/: the prelude of twelve lines, the nine and the eleven equivalent to it with the theorems both
# ways, what they give, and the kernel's theorems read over the eleven.
#   bash prelude/check.sh WORK      from the Lean folder; WORK: a folder where `bash check.sh WORK` has built the
#                                   command of the audits, WORK/axioms/AuditCmd.olean
# The Lean folder's check.sh runs it before native/, which imports its copies; alone, it needs Lean on the path.
# 1. The kernel over a variable sort of words: gen_kernel.py writes the fourteen modules of ternary/ but Prelude3 into
#    WORK/prelude, `tri` for `Word.tri`, with `{Word : Type}` and `{tri : Word → Word → Word → Word}` as variables,
#    and Lean builds them with that folder alone on its path (not ternary/, whose modules have the same names); each
#    `#print axioms` line of theirs, 830 in all, says that the theorem depends on no axiom.
# 2. The scan (axioms/ScanCmd.lean, axioms/ScanPrelude.lean): every theorem of those modules with its binders in order,
#    830 lines.
# 3. The files: the .lean files of prelude/ are the sixteen of ORDER below, and no other.
# 4. The form of every .lean file of prelude/: `module`, then `prelude`; it imports files of prelude/ and the kernel's
#    copies alone; outside its comments none of `axiom`, `opaque`, `unsafe`, `extern`, `implemented_by`, `partial`,
#    `inductive`, `structure`, `class`, `instance`, `Eq`, `And`, `Or`, `Exists`, `False`, `True`, `Nat`, `Classical`,
#    a recursor, `noConfusion`, `match`, `by`, `sorry`, `decide`, `private`, `protected`, a declared name with a component that begins with `_`, a name quoted in `«»`, or the symbols of a connective or of an equation;
#    a `def` only in SixRead, each a reading `def N := @Tristar3.N Word ...` of the kernel's theorem of its name, none
#    read twice; no other file defines anything (the closings of Closing are ties written out).
# 5. The lines: Prelude.lean writes twelve lines as section variables and declares nothing: the six letter-free ones
#    (pushM, pullM, sym; nest, tsen, trans) and the six exchanges, the closed ties [p q [q q q]] ~ [q q [q r q]]
#    at their pivots; Nine.lean writes nine lines, an equivalent form (carry, pullF, pullB, the exchanges eTFB,
#    eTBF, eFBT, sym, trans, nest) and declares nothing; pushM is carry, and sym, trans and nest are the same in both. Exchanges.lean proves the meet, meet_of, from sym and trans, and
#    the three other exchanges, eBTF, eFTB and eBFT, each a theorem binding the nine lines word for word and concluding
#    its tie. Parts.lean proves refl_of (a word tied to itself), glue_of (the outer associativity), pushF_of and pushB_of
#    (the push into the last and the first place), and pullF_of and pullB_of, lines of Nine.lean, each binding letter-free
#    lines of Prelude.lean and no other hypothesis but its own premise; and pullM_of and tsen_of, each binding letter-free
#    lines of Nine.lean and concluding the line of Prelude.lean. So each
#    line of either is a line of the other or a theorem over it. The eleven lines (carry, pullF, pullB, the six exchanges,
#    the meet, nest) are, word for word, the section variables of SixRead and of the files of chains.
# 6. Lean builds every file in the order of its imports with WORK/prelude alone on its path, and prints nothing but,
#    for each `#print axioms` line, that the theorem depends on no axiom.
# 7. The audit (axioms/AuditPrelude.lean, the command `#audit` of axioms/AuditCmd.lean): every constant of the copies,
#    of the prelude and of the files read over it depends on no axiom, and no theorem names a recursor; the modules
#    audited, read off Lean's output, are the fourteen copies and the sixteen files of prelude/.
# 8. The counts: the readings of the kernel's theorems, and the theorems of Any3, of Exchanges, of Parts, of the
#    closings, of the place sets, of Ties (the exchanges at every word from the ties, and the ties back) and of the chains, each
#    against the number written below.
# Optional, reusing an earlier run (KERNEL_LEAN_KEYS, KERNEL_LEAN_REUSE; ../check.sh): the runs of Lean of 1, 2 and 6 are
# keyed by the version of Lean, the name of the output, the source and the modules it imports, at every depth. The audit
# always runs.
set -u
D=$(cd "$(dirname "$0")" && pwd); L=$(cd "$D/.." && pwd); W=${1:?usage: check.sh WORK}; ok=1
W=$(cd "$W" && pwd); P="$W/prelude"; rm -rf "$P"; mkdir -p "$P"; export KERNEL_LEAN_WORK="$W"
[ -f "$W/axioms/AuditCmd.olean" ] || { echo "FAIL: $W/axioms has no built AuditCmd"; exit 1; }
KMODS="Q6 Q6Braid Q6Colour Q6Scale Q6Levels5 Q6Cubes Q6Frame5 Q6Rows Q6Hub Q6Meet9 Q6Merge Q6Quot Q6Tower Q6Turns"
# the files of prelude/, in the order of their imports
ORDER="Prelude Nine RGRules Base6 Orb3 TriB TriC Any3 Exchanges Parts SixRead Places Closing Ties ENative ENativeSix1"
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
# 3. the files
have=$(cd "$D" && ls *.lean | sed 's/\.lean$//' | LC_ALL=C sort | tr '\n' ' ')
want=$(printf '%s\n' $ORDER | LC_ALL=C sort | tr '\n' ' ')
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
       r'\bprivate\b', r'\bprotected\b', r'\b(?:theorem|def|abbrev|namespace)\s+(?:[^\s.]+\.)*_', r'«',
       r'native_decide', r'∃', r'∧', r'∨', r'¬', r'=(?!>)(?<!:=)']
for f in files:
    t = open(os.path.join(d, f + '.lean'), encoding='utf-8').read()
    if not t.startswith('module\n\nprelude\n'): print(f'FAIL form {f}: not module, then prelude'); bad = 1
    c = code(t)
    for b in BAN:
        if re.search(b, c): print(f'FAIL form {f}: has {b}'); bad = 1
    if f in ('Exchanges', 'Parts') and re.search(r'\b(?:include|omit)\b', c):   # their theorems bind the lines written
        print(f'FAIL form {f}: includes a section variable'); bad = 1
    for imp in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(.*)$', c, re.M):
        for m in imp.split():
            if m not in files and m not in kmods: print(f'FAIL form {f}: imports {m}, no file of prelude/ or copy of the kernel'); bad = 1
    defs = re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*def\s+(\S+)', c, re.M)
    if f == 'SixRead':
        thms = [r.split('|')[1] for r in open(scan, encoding='utf-8').read().split('\n') if r]
        reads = re.findall(r'^def (\S+) := @Tristar3\.(\S+) Word ', c, re.M)
        if len(reads) != len(defs) or any(a != b for a, b in reads):
            print('FAIL form SixRead: a definition that is not the reading of the kernel\'s theorem of its name'); bad = 1
        if set('Tristar3.' + a for a, _ in reads) - set(thms) or len(set(reads)) != len(reads):
            print('FAIL form SixRead: a reading of no theorem of the kernel, or one read twice'); bad = 1
    elif defs: print(f'FAIL form {f}: defines {defs}'); bad = 1
# the lines
def block(t, start):   # the lines of the variable block from `start` to the first blank line, outside comments
    t = t.split(start, 1)[1].split('\n\n', 1)[0]
    t = code(t)
    return [re.sub(r'\s+', ' ', l).strip() for l in re.findall(r'\(\w+ : (?:∀|K )[^\n]*\)', t)]
def written(f, want):   # the lines a file writes, under the names `want`; the file declares nothing
    global bad
    t = open(os.path.join(d, f + '.lean'), encoding='utf-8').read()
    if re.search(r'^\s*(theorem|def|abbrev|lemma|example)\b', code(t), re.M): print(f'FAIL lines: {f}.lean declares something'); bad = 1
    ls = block(t, 'section TriStar\n')
    names = [re.match(r'\((\w+) :', l).group(1) for l in ls]
    if names != want: print(f'FAIL lines: the lines of {f}.lean are {names}'); bad = 1
    return ls
SIX = ('BTF', 'FTB', 'TFB', 'BFT', 'TBF', 'FBT')
prelude = written('Prelude', ['pushM', 'pullM', 'sym', *('e' + e for e in SIX), 'nest', 'tsen', 'trans'])
lines = written('Nine', ['carry', 'pullF', 'pullB', 'eTFB', 'eTBF', 'eFBT', 'sym', 'trans', 'nest'])
# the exchanges: each one closed tie at its pivot, [p q [q q q]] ~ [q q [q r q]]; at every word they are theorems (Ties)
def tie(p, q, r): return f'(e{p}{q}{r} : K (tri {p} {q} (tri {q} {q} {q})) (tri {q} {q} (tri {q} {r} {q})))'
if lines[3:6] != [tie(*e) for e in ('TFB', 'TBF', 'FBT')]:
    print('FAIL lines: the three exchanges of Nine.lean are not the closed ties eTFB, eTBF, eFBT at their pivots'); bad = 1
MEET = '(meet : ∀ a b c : Word, K a c → K b c → K a b)'
if prelude[3:9] != [tie(*e) for e in SIX]:
    print('FAIL lines: Prelude.lean does not write the six exchanges as closed ties at their pivots'); bad = 1
if [prelude[0].replace('pushM', 'carry'), prelude[2], prelude[11], prelude[9]] != [lines[0], *lines[6:]]:
    print('FAIL lines: the push between two words, sym, trans and nest are not the same lines in Prelude.lean and Nine.lean'); bad = 1
# the meet and the three others: theorems of Exchanges.lean under their names; the meet binding sym and trans as
# Nine.lean writes them and concluding the meet, each exchange binding the nine lines in their order, word for word,
# and concluding its closed tie
ex = code(open(os.path.join(d, 'Exchanges.lean'), encoding='utf-8').read())
thms = re.findall(r'^theorem (\w+) (.*?) :\n\s*(K [^\n]*) :=$', ex, re.M | re.S)
if (not thms or thms[0][0] != 'meet_of' or thms[0][2].strip() != 'K a b'
        or re.sub(r'\s+', ' ', thms[0][1]).strip() != ' '.join(lines[6:8]) + ' (a b c : Word) (h1 : K a c) (h2 : K b c)'):
    print('FAIL lines: Exchanges.lean does not open with meet_of, binding sym and trans and concluding the meet'); bad = 1
thms = thms[1:]
want = [(n, '(e%s : %s)' % (n[1:], c)) for n, c in
        ((f'e{p}{q}{r}', f'K (tri {p} {q} (tri {q} {q} {q})) (tri {q} {q} (tri {q} {r} {q}))') for p, q, r in ('BTF', 'FTB', 'BFT'))]
got = [(n, '(e%s : %s)' % (n[1:], c.strip())) for n, _, c in thms]
if got != want or any([re.sub(r'\s+', ' ', b).strip() for b in re.findall(r'\(\w+ : (?:∀|K )[^\n]*\)', bs)] != lines
                      for _, bs, _ in thms):
    print('FAIL lines: Exchanges.lean is not meet_of, eBTF, eFTB, eBFT, each exchange binding the nine lines and concluding its tie'); bad = 1
# the split lines, both ways: each theorem of Parts.lean binds letter-free lines of the one file, word for word and in its
# order, then the words of a line of the other and that line's own premise if it has one, and concludes the line's tie:
# read with those words and that premise as `∀` and `→`, its statement is the line, word for word. Four conclude no line:
# refl_of, a word tied to itself, glue_of, the outer associativity, and pushF_of and pushB_of, the push into an outer place
def groups(t):   # the binder groups `(...)` of a theorem, each a text
    out, depth, k = [], 0, 0
    for i, ch in enumerate(t):
        if ch == '(':
            if depth == 0: k = i
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth == 0: out.append(t[k:i + 1])
    return out
pt = code(open(os.path.join(d, 'Parts.lean'), encoding='utf-8').read())
free = {'Prelude': prelude[:3] + prelude[9:], 'Nine': lines[:3] + lines[6:]}
line = {re.match(r'\((\w+) :', l).group(1): l for l in free['Nine'] + free['Prelude']}
line['refl'] = '(refl : ∀ d : Word, K d d)'
line['glue'] = '(glue : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a b (tri l d e)))'
line['pushF'] = '(pushF : ∀ a b u v : Word, K u v → K (tri a b u) (tri a b v))'
line['pushB'] = '(pushB : ∀ a b u v : Word, K u v → K (tri u a b) (tri v a b))'
found = []
for n, bs, c in re.findall(r'^theorem (\w+)_of (.*?) :\n\s*(K [^\n]*) :=$', pt, re.M | re.S):
    gs = groups(re.sub(r'\s+', ' ', bs))
    src = 'Nine' if n in ('pullM', 'tsen') else 'Prelude'
    hyps = [g for g in gs if ': ∀' in g]
    rest = [g for g in gs if g not in hyps]
    if [h for h in free[src] if h in hyps] != hyps or gs[:len(hyps)] != hyps:
        print(f'FAIL lines: {n}_of of Parts.lean binds other than letter-free lines of {src}.lean, in its order'); bad = 1
    words = rest[0][1:-1] if rest else ''
    prem = ''.join(re.sub(r'^\([hk] : (.*)\)$', r'\1 → ', g) for g in rest[1:])
    if f'({n} : ∀ {words}, {prem}{c.strip()})' != line.get(n):
        print(f'FAIL lines: {n}_of of Parts.lean does not conclude the line {n}'); bad = 1
    found.append(n)
if found != ['refl', 'glue', 'pushF', 'pushB', 'pullF', 'pullB', 'pullM', 'tsen']:
    print(f'FAIL lines: the theorems of Parts.lean are {found}'); bad = 1
# the eleven of the readings and of the chains: carry, pullF, pullB, the six exchanges in the order eBTF eFTB eTFB eBFT
# eTBF eFBT, the meet and nest
eleven = lines[:3] + [tie(*e) for e in ('BTF', 'FTB', 'TFB', 'BFT', 'TBF', 'FBT')] + [MEET] + lines[8:]
if block(open(os.path.join(d, 'SixRead.lean'), encoding='utf-8').read(), 'section TriStar\n') != eleven:
    print('FAIL lines: the section variables of SixRead are not the eleven lines'); bad = 1
for f in (f for f in files if f.startswith('ENative')):
    t = open(os.path.join(d, f + '.lean'), encoding='utf-8').read()
    if block(t, 'section Lines\n') != eleven:
        print(f'FAIL lines: the section variables of {f} are not the eleven lines'); bad = 1
if not bad: print('form: every file module and prelude; the twelve lines in Prelude.lean, its exchanges closed ties, the '
                  'nine in Nine.lean; the meet and the three other exchanges theorems of Exchanges.lean over the nine, and '
                  'the letter-free lines of each file theorems of Parts.lean over those of the other; the eleven word for '
                  'word in SixRead and in the chains')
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
r=$(cnt SixRead def); a=$(cnt Any3 theorem); ex=$(cnt Exchanges theorem); pa=$(cnt Parts theorem); cl=$(cnt Closing theorem)
pl=$(cnt Places theorem)
ti=$(cnt Ties theorem)
ch=$(cat "$D"/ENative*.lean | grep -c '^theorem ')
[ "$r $a $ex $pa $cl $pl $ti $ch" = "40 18 4 8 3 5 12 79" ] \
  || { echo "FAIL the counts: $r $a $ex $pa $cl $pl $ti $ch, not 40 18 4 8 3 5 12 79"; ok=0; }
if [ $ok = 1 ]; then
  echo "counts: $r theorems of the kernel read over the eleven lines, Any3 $a, the meet and the three exchanges over the nine $ex, the letter-free lines of the nine and the twelve from each other, reflexivity, the glue and the outer pushes $pa, the closings at a letter's cube $cl, the place sets $pl, the exchanges at every word from the ties and back $ti, the chains $ch; $c constants audited, none depends on an axiom"
  echo "PRELUDE: ALL GOOD"
else echo "PRELUDE: FAILED"; exit 1; fi
