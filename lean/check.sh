#!/usr/bin/env bash
# The Lean of the kernel, built and audited. Lean 4.35.0: ~/.lean/lean-4.35.0-linux/bin if present, else `lean` on PATH.
#   lean/check.sh [WORK]
# Every file is a module of Lean's module system (its first line is `module`).
# - `ternary/` and `letters/`, the kernel: the line after `module` is `prelude`, and every import is a file of the same
#   folder, so not even Lean's Init is imported: no axiom exists unless a file declares one. A file passes when Lean
#   exits 0, its text has no `axiom`, `opaque`, `unsafe`, `extern` or `implemented_by` and declares no inductive type,
#   every theorem is printed, and every `#print axioms` line says "does not depend on any axioms".
# - `steps/`: the one-step theorems that `bridge/` imports or that the article cites. The rules of the kernel folders,
#   except that a file may also import `ternary/`; no kernel file imports `steps/`.
# - `bridge/`: the free model, read with Lean's core library and inductive types. A bridge file is not `prelude`, says
#   "**A bridge**" in its first `/-! -/` block, and depends on no axiom (not propext, Quot.sound or Classical.choice).
# Then the audits, which read Lean's environment rather than the text: `axioms/Audit.lean` and `axioms/AuditBridge.lean`
# find no axiom in any constant and, outside `bridge/`, no theorem that names a recursor; `#shape` checks that each
# import of the kernel and of `steps/` is a file of its folder and that every constant is a theorem or a safe definition
# of a term (no inductive type, constructor, recursor, axiom, opaque constant, quotient, unsafe or partial definition, or
# proof stated as a definition); `axioms/Core.lean` checks that every theorem of `ternary/` and `letters/` rests on none
# of the marks REC to EMPTY of `axioms/AuditDeep.lean`. The modules built, audited and read must each be the files of
# their folders. Last, `neutral.py` checks that the Church form of the words adds nothing. A text that cannot be read
# (a carriage return, a byte that is not UTF-8) fails the file.
set -uo pipefail
D=$(cd "$(dirname "$0")" && pwd)
W=$(mkdir -p "${1:-/tmp/kernel-lean-check}" && cd "${1:-/tmp/kernel-lean-check}" && pwd)
export PATH="$HOME/.lean/lean-4.35.0-linux/bin:$PATH"
bad=0; total=0; kernel=0; built=""; bbuilt=""; rm -f "$W/scan.tsv"
scan() {  # file -> header (1 module then prelude, 0 module alone, 2 not a module), forbidden words, theorems not printed, inductive types, marker, theorems, imports
  python3 -I - "$1" <<'PY'
import re, sys
raw = open(sys.argv[1], 'rb').read()
if b'\r' in raw:   # Python's text mode reads a lone carriage return as a line end, Lean's line comment does not
    print('a carriage return', file=sys.stderr); sys.exit(3)
try:
    t = raw.decode('utf-8')
except UnicodeDecodeError as e:
    print(f'not UTF-8 ({e.reason} at byte {e.start})', file=sys.stderr); sys.exit(4)
lines = [l.strip() for l in t.split('\n')]
after = next((l for l in lines[1:] if l), '')
first = 2 if lines[0] != 'module' else int(after == 'prelude')   # 1: module then prelude; 0: module alone
out, i, depth = [], 0, 0
while i < len(t):
    if t.startswith('/-', i): depth += 1; i += 2; continue
    if depth and t.startswith('-/', i): depth -= 1; i += 2; continue
    if depth: i += 1; continue
    if t.startswith('--', i):
        j = t.find('\n', i); i = len(t) if j < 0 else j; continue
    out.append(t[i]); i += 1
code = ''.join(out)
bad = len(re.findall(r'\b(axiom|opaque|unsafe|extern|implemented_by)\b', code))
ind = len(re.findall(r'\binductive\b', code))
thl = re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*theorem\s+(\S+)', code, re.M)
thms = set(thl)
prs = {re.sub(r'^(?:Tristar3|Centre)\.', '', n) for n in re.findall(r'^\s*#print\s+axioms\s+(\S+)', code, re.M)}
head = re.search(r'/-!(.*?)-/', t, re.S)
marker = int(bool(head) and '**A bridge**' in head.group(1))
imps = [m for line in re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.*)$', code, re.M) for m in line.split()]
print(int(first), bad, len(thms - prs), ind, marker, len(thl), ','.join(imps) or '-')
PY
}
run() {  # folder, file stem
  local dir=$1 n=$2 out rc a o p t f x u i k m lp imp sc se
  mkdir -p "$W/$dir"; out="$W/$dir/$n.out"
  case $dir in
    bridge) lp="$W/bridge:$W/steps:$W/ternary" ;;
    steps) lp="$W/steps:$W/ternary" ;;
    *) lp="$W/$dir" ;;
  esac
  (cd "$D/$dir" && LEAN_PATH="$lp" lean -o "$W/$dir/$n.olean" "$n.lean") > "$out" 2>&1; rc=$?
  a=$(grep -c "does not depend on any axioms" "$out"); o=$(grep -vc "does not depend on any axioms" "$out")
  p=$(grep -cE "^[[:space:]]*#print axioms" "$D/$dir/$n.lean")
  local sok=1
  sc=$(scan "$D/$dir/$n.lean" 2> "$W/$dir/$n.scan"); se=$?
  read -r f x u i k t m <<< "$sc"
  if [ "$se" -ne 0 ] || ! [[ "$f $x $u $i $k $t" =~ ^[0-9]+\ [0-9]+\ [0-9]+\ [0-9]+\ [0-9]+\ [0-9]+$ ]] || [ -z "${m:-}" ] \
    || ! [[ "$a $o $p" =~ ^[0-9]+\ [0-9]+\ [0-9]+$ ]]; then   # the scan fails closed: the file fails, the text tests are skipped
    bad=1; sok=0; echo "FAIL $dir/$n: the scan of the text failed: $(tr '\n' ' ' < "$W/$dir/$n.scan" | head -c 300)"
    t=0
  fi
  printf '%s\t%s\t%s\n' "$dir" "$n" "$t" >> "$W/scan.tsv"
  total=$((total + t)); if [ "$dir" = bridge ]; then bbuilt="$bbuilt $n"; else built="$built $n"; fi
  { [ "$dir" = ternary ] || [ "$dir" = letters ]; } && kernel=$((kernel + t))
  if [ "$sok" -eq 0 ]; then
    if [ "$rc" -ne 0 ]; then echo "FAIL $dir/$n: Lean exits $rc"; tail -5 "$out"; fi
    return
  fi
  printf '%-8s %-12s exit %s, %3s theorems, %3s printed, %3s with no axiom, %s forbidden words, %s other lines\n' \
    "$dir" "$n" "$rc" "$t" "$p" "$a" "$x" "$o"
  if [ "$f" -eq 2 ]; then bad=1; echo "FAIL $dir/$n: the first line is not module"; fi
  if [ "$dir" != bridge ] && [ "$f" -eq 0 ]; then bad=1; echo "FAIL $dir/$n: the line after module is not prelude"; fi
  if [ "$dir" != bridge ] && [ "$m" != - ]; then
    for imp in ${m//,/ }; do
      if [ -f "$D/$dir/$imp.lean" ] || { [ "$dir" = steps ] && [ -f "$D/ternary/$imp.lean" ]; }; then :
      else bad=1; echo "FAIL $dir/$n: imports $imp, which is not a file of $dir/"; fi
    done
  fi
  if [ "$dir" = bridge ] && { [ "$f" -eq 1 ] || [ "$k" -ne 1 ]; }; then
    bad=1; echo "FAIL $dir/$n: a bridge file starts with prelude, or its header does not say it is a bridge"; fi
  if [ "$rc" -ne 0 ] || [ "$o" -ne 0 ] || [ "$x" -ne 0 ] || [ "$a" -ne "$p" ]; then bad=1; echo "FAIL $dir/$n"; tail -5 "$out"; fi
  if [ "$u" -ne 0 ]; then bad=1; echo "FAIL $dir/$n: $u theorems not printed"; fi
  if [ "$dir" != bridge ] && [ "$i" -ne 0 ]; then bad=1; echo "FAIL $dir/$n: declares an inductive type"; fi
}
for n in Tri3 NF3 Move3 Pairs3 Cube3 Flat3 Twelve3 Levels3; do run ternary "$n"; done
for n in NF3Steps Move3Steps Pairs3Steps NF3FormSteps; do run steps "$n"; done
for n in Letters3 Centre3 Return3 Turn3 Norm3 Read3 Rung3 Shell4 Nest3; do run letters "$n"; done
for n in Free3 Insert3 Count3 Central3 OddPart Starred3 Strings16 Read16 Rho3 String3; do run bridge "$n"; done
mkdir -p "$W/axioms"; LP="$W/axioms:$W/ternary:$W/steps:$W/letters:$W/bridge"
if (cd "$D/axioms" && LEAN_PATH="$LP" lean -o "$W/axioms/AuditCmd.olean" AuditCmd.lean) > "$W/auditcmd.out" 2>&1 \
  && (cd "$D/axioms" && LEAN_PATH="$LP" lean Audit.lean) > "$W/audit.out" 2>&1 \
  && (cd "$D/axioms" && LEAN_PATH="$LP" lean AuditBridge.lean) > "$W/auditbr.out" 2>&1; then
  echo "audit    every constant of ternary/, letters/ and steps/: no axiom, no recursor named by a theorem"
  echo "audit    every constant of the bridge: no axiom"
else bad=1; echo "FAIL audit"; cat "$W/auditcmd.out"; grep -hE "AXIOM|RECURSOR|error" "$W/audit.out" "$W/auditbr.out" | head -10; fi
if (cd "$D/axioms" && LEAN_PATH="$LP" lean -o "$W/axioms/AuditDeep.olean" AuditDeep.lean) > "$W/auditdeep.out" 2>&1 \
  && (cd "$D/axioms" && LEAN_PATH="$LP" lean Core.lean) > "$W/core.out" 2>&1; then :
else bad=1; echo "FAIL core: the core gate did not run"; tail -5 "$W/auditdeep.out" "$W/core.out"; fi
if python3 -I - "$D" "$W" "$built" "$bbuilt" <<'PY'
import glob, os, re, sys
d, w, built, bbuilt = sys.argv[1], sys.argv[2], set(sys.argv[3].split()), set(sys.argv[4].split())
def stems(*folders):
    return {os.path.basename(p)[:-len('.lean')] for f in folders for p in glob.glob(os.path.join(d, f, '*.lean'))}
files, kfiles, bfiles = stems('ternary', 'letters', 'steps'), stems('ternary', 'letters'), stems('bridge')
def read(outs, tail):  # the modules that Lean's audit reported, from its output, not from the text of the audit files
    got = set()
    for o in outs:
        if not os.path.exists(os.path.join(w, o)): continue
        for m in re.findall(r'audit \[([^\]]*)\]: \d+ constants, ' + tail, open(os.path.join(w, o)).read(), re.M):
            got |= set(m.replace(',', ' ').split())
    return got
audited = read(('audit.out',), r'no axiom, no recursor named by a theorem')
baudited = read(('auditbr.out',), r'no axiom\s*$')
SIX = {'REC', 'NAT', 'STEP', 'MAPS', 'PAIR', 'CARRIER', 'ONESTEP', 'EMPTY'}
core = os.path.join(w, 'core.out')
deep = re.findall(r'^DEEP\|([^|]+)\|([^|]+)\|([^|]+)\|([^|\s]+)', open(core).read() if os.path.exists(core) else '', re.M)
cread = {m for (m, n, dm, am) in deep}
ok = True
for name, got, want, where in (('built', built, files, 'ternary/, letters/ and steps/'),
                               ('audited', audited, files, 'ternary/, letters/ and steps/'),
                               ('built', bbuilt, bfiles, 'bridge/'), ('audited', baudited, bfiles, 'bridge/'),
                               ('read by the core gate', cread, kfiles, 'ternary/ and letters/')):
    if got != want:
        ok = False
        print(f'FAIL the modules {name} are not the files of {where}: '
              f'missing {sorted(want - got)}, not a file {sorted(got - want)}')
# the shape, read from Lean's environment by `#shape` in `Audit.lean`, not from the text
aud = open(os.path.join(w, 'audit.out')).read() if os.path.exists(os.path.join(w, 'audit.out')) else ''
folder = {s: f for f in ('ternary', 'letters', 'steps') for s in stems(f)}
imports = {m: [x for x in i.split(',') if x] for m, i in re.findall(r'^(?:[^\n]*[ \t])?IMPORTS\|([^|\s]+)\|(\S*)$', aud, re.M)}
if set(imports) != files:
    ok = False
    print(f'FAIL the modules read for their shape are not the files of ternary/, letters/ and steps/: '
          f'missing {sorted(files - set(imports))}, not a file {sorted(set(imports) - files)}')
for m, imps in sorted(imports.items()):
    f = folder.get(m, '?')
    allowed = stems(f) | (stems('ternary') if f == 'steps' else set())
    for x in imps:
        if x not in allowed:
            ok = False
            print(f'FAIL {f}/{m}: Lean reads the import {x}, which is not a file of {f}/'
                  + (' or ternary/' if f == 'steps' else ''))
for m, n, what in re.findall(r'^(?:[^\n]*[ \t])?SHAPE\|([^|]+)\|([^|]+)\|(.+)$', aud, re.M):
    ok = False
    print(f'FAIL {folder.get(m, "?")}/{m}: {n} is {what}, not a theorem or a definition of a term')
thms = {}
for m, n in re.findall(r'^(?:[^\n]*[ \t])?THM\|([^|]+)\|(\S+)$', aud, re.M):
    thms.setdefault(m, set()).add(n)
scanned = {}
if os.path.exists(os.path.join(w, 'scan.tsv')):
    for line in open(os.path.join(w, 'scan.tsv')):
        f, m, c = line.rstrip('\n').split('\t')
        scanned[m] = int(c)
for m in sorted(files):
    f = folder.get(m, '?')
    o = os.path.join(w, f, m + '.out')
    printed = set(re.findall(r"^'(.+)' does not depend on any axioms$", open(o).read(), re.M)) if os.path.exists(o) else set()
    missing = sorted(thms.get(m, set()) - printed)
    if missing:
        ok = False
        print(f'FAIL {f}/{m}: {len(missing)} theorems that Lean declares are not printed: {", ".join(missing[:5])}')
    if scanned.get(m) != len(thms.get(m, set())):
        ok = False
        print(f'FAIL {f}/{m}: the scan of the text counts {scanned.get(m)} theorems, Lean {len(thms.get(m, set()))}')
marked = [(m, n, sorted(set(am.split(',')) & SIX)) for (m, n, dm, am) in deep if set(am.split(',')) & SIX]
for m, n, k in marked[:10]:
    print(f'FAIL core {m}: {n} rests on {",".join(k)}')
if marked:
    ok = False
    print(f'FAIL core: {len(marked)} theorems of ternary/ and letters/ carry one of the marks REC to EMPTY')
else:
    print(f'core     {len(deep)} theorems of ternary/ and letters/, each resting on none of the marks REC to EMPTY')
sys.exit(0 if ok else 1)
PY
then echo "modules  every file of ternary/, letters/, steps/ and bridge/ built and audited, the kernel read by the core gate"
  echo "shape    read from Lean: each import of ternary/, letters/ and steps/ a file of its folder, every constant a theorem or a definition of a term, every theorem printed"
else bad=1; fi
if python3 -I "$D/neutral.py" "$W/neutral" > "$W/neutral.out" 2>&1; then
  echo "neutral  the Church form adds nothing: every declaration of ternary/ and letters/ compiles over a bare signature and over an inductive word"
else bad=1; echo "FAIL neutral"; grep -E "NOT NEUTRAL|drop different|failed|no fixed point|no Lean|Error|error" "$W/neutral.out" | head -10; fi
echo "theorems: $total, of which the kernel (ternary/ and letters/): $kernel"
if [ "$bad" -eq 0 ]; then echo "ALL GOOD"; else echo "SOMETHING FAILED"; fi
exit $bad
