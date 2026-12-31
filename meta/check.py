"""The metatheorems' Lean, built and audited.

    python3 -I meta/check.py [WORK]            the check
    python3 -I meta/check.py --write [WORK]    statements.tsv written from what Lean built, then the check

1. The files are read as text. Each starts with `module`; it imports files of base/, monoid/ and models/ alone; it says
   in its opening comment what it is (a bridge, a metatheorem, or a file these read); and it has no word by which Lean
   takes a statement with no proof (`sorry`, `axiom`, `native_decide` and their kin). `Twelve` (base/Twelve.lean) has the
   twelve laws of lean/prelude/Prelude.lean, each field the law of that name word for word, in no other number. The
   audit and the Lake project name every file. The Palomar entry, palomar/, whose Challenge states its theorems with
   `sorry` by design, is no file of these folders: `lake build Palomar` builds it and Palomar's comparator checks it.
   No proof uses a tactic that finds its own step (`first`, `try`, `repeat`, `assumption`, `simp`, `omega` and their
   kin): each case is written with its step. The Solutions of palomar/ are read for these too.
2. Lean 4.35.0 builds every file, a file after those it imports, three at a time. Optional, reusing an earlier run: with
   KERNEL_LEAN_STORE set to a folder, ../lean/leanmemo.py keeps each run there and takes it when the file and all it
   reads are the same.
3. The audit (Audit.lean) reads Lean's own record of every constant built: none depends on an axiom, `sorry` among them.
4. The statements. `statements.tsv` pins, for each file, the number of its theorems, definitions, inductive types and
   constructors and the sha256 of their lines, sorted: the name, the statement as Lean prints it, and for a definition
   its value. A theorem dropped, added, renamed or stated otherwise, or a definition changed, changes the line of its
   file; a proof does not.
5. The entries of palomar/, read as text and not built: comparator.json names the theorems of the Challenge, the Solution
   states each word for word as the Challenge does, and each name of these files that a Solution writes in full is one.

It ends in "META LEAN: ALL GOOD" and exits 0, or fails."""
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

D = pathlib.Path(__file__).resolve().parent
LEAN = D.parent / 'lean'
FOLDERS = ('base', 'monoid', 'models')
AT_ONCE = 3
BANNED = (r'\b(sorry|admit|axiom|opaque|unsafe|extern|implemented_by|native_decide|csimp|reduceBool|ofReduceBool|'
          r'debug\.\w+|run_cmd|run_meta|elab|elab_rules|initialize)\b')
SEARCHES = (r"(?<![\w.'])(first(?=\s*\|)|try|repeat'?|any_goals|assumption|apply_assumption|contradiction|exists|"
            r"simp|simp_all|simpa|dsimp|omega|linarith|nlinarith|positivity|norm_num|aesop|tauto|grind|"
            r"solve_by_elim|apply_rules|exact\?|apply\?|decide\?)(?![\w'])")
bad = []


def code(text):
    """the text without its comments, which may hold comments"""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith('-/', i):
            depth, i = depth - 1, i + 2
        elif not depth and text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return ''.join(out)


def groups(text):
    """the pairs (name, type) of the binders `(name : type)` at the outermost brackets of a text"""
    out, depth, start = [], 0, 0
    for i, c in enumerate(text):
        if c == '(':
            if not depth:
                start = i + 1
            depth += 1
        elif c == ')':
            depth -= 1
            if not depth and ' : ' in text[start:i]:
                name, kind = text[start:i].split(' : ', 1)
                out.append((name.strip(), ' '.join(kind.split())))
    return out


files = {}
for folder in FOLDERS:
    for p in sorted((D / folder).glob('*.lean')):
        if p.stem in files:
            bad.append(f'two files have the name {p.stem}')
        files[p.stem] = p
reads = {}
for name, p in files.items():
    text = p.read_text(encoding='utf-8')
    body = code(text)
    if not text.startswith('module\n'):
        bad.append(f'{p.parent.name}/{name}: the header is not `module`')
    if '/-!' not in text:
        bad.append(f'{p.parent.name}/{name}: no opening comment')
    mark = {'monoid': 'bridge', 'models': 'etatheorem'}.get(p.parent.name)
    if mark and mark not in text:
        bad.append(f'{p.parent.name}/{name}: does not say what it is')
    reads[name] = re.findall(r'^(?:public |private |meta )*import (?:all )?(\S+)', body, re.M)
    for m in reads[name]:
        if m not in files:
            bad.append(f'{p.parent.name}/{name}: imports {m}, which is no file of this folder')
    for w in sorted(set(re.findall(BANNED, re.sub(r'#print axioms \S+', '', body)))):
        bad.append(f'{p.parent.name}/{name}: the word {w}')
    for w in sorted(set(re.findall(SEARCHES, body))):
        bad.append(f'{p.parent.name}/{name}: the tactic {w}, which finds its own step')
for p in sorted((D / 'palomar').rglob('Solution.lean')):
    for w in sorted(set(re.findall(SEARCHES, code(p.read_text(encoding='utf-8'))))):
        bad.append(f'{p.relative_to(D)}: the tactic {w}, which finds its own step')

# the twelve laws, word for word those of the prelude
laws = groups(' '.join(re.findall(r'^variable\b(.*?)(?=^variable\b|^end\b)', code(
    (LEAN / 'prelude' / 'Prelude.lean').read_text(encoding='utf-8')), re.M | re.S)))
laws = [(n, t) for n, t in laws if n not in ('tri', 'F B T', 'K')]
block = re.search(r'^structure Twelve\b.*? where\n(.*?)\n\n', code(files['Twelve'].read_text(encoding='utf-8')),
                  re.M | re.S).group(1)
fields = [tuple(' '.join(x.split()) for x in line.split(' : ', 1)) for line in block.split('\n')]
if sorted(fields) != sorted(laws) or len(laws) != 12:
    bad.append('Twelve is not the twelve laws of lean/prelude/Prelude.lean')

audit = (D / 'Audit.lean').read_text(encoding='utf-8')
listed = re.findall(r'^import all (\S+)', audit, re.M)
if sorted(listed) != sorted(files) or sorted(re.findall(r'`(\w+)', audit.split('#[', 1)[1].split(']', 1)[0])) != sorted(files):
    bad.append('Audit.lean does not read every file, and no other')
libs = (D / 'lakefile.toml').read_text(encoding='utf-8').split('[[lean_lib]]')[1:]
if sorted(n for lib in libs if re.search(r'^srcDir = "(\w+)"', lib, re.M).group(1) in FOLDERS
          for r in re.findall(r'^roots = \[([^\]]*)\]', lib, re.M) for n in re.findall(r'"(\w+)"', r)) != sorted(files):
    bad.append('lakefile.toml does not name every file, and no other')

if bad:
    print('\n'.join('FAIL ' + b for b in bad) + '\nMETA LEAN: FAILED')
    sys.exit(1)

args = [a for a in sys.argv[1:] if a != '--write']
work = pathlib.Path(args[0] if args else tempfile.mkdtemp()).resolve()
out = work / 'meta'
out.mkdir(parents=True, exist_ok=True)
version = (D / 'lean-toolchain').read_text().strip().rsplit(':', 1)[1].lstrip('v')
own = pathlib.Path.home() / f'.lean/lean-{version}-linux/bin'
env = dict(os.environ, LEAN_PATH=str(out), KERNEL_LEAN_WORK=str(work))
if own.is_dir():
    env['PATH'] = f'{own}:{env["PATH"]}'
try:
    seen = subprocess.run(['lean', '--version'], env=env, capture_output=True, text=True).stdout
except FileNotFoundError:
    seen = ''
if f'version {version},' not in seen:
    print(f'FAIL Lean {version} is not installed\nMETA LEAN: FAILED')
    sys.exit(1)


def build(name):
    """Lean on one file: the lines it fails with, or none; each `#print axioms` must name no axiom"""
    p, log = files[name], out / f'{name}.out'
    rc = subprocess.run([sys.executable, '-I', str(LEAN / 'leanmemo.py'), str(log), str(p.parent), name,
                         str(out / f'{name}.olean')], env=env).returncode
    said = log.read_text(encoding='utf-8')
    if rc or 'depends on axioms' in said or 'error' in said or 'warning' in said:
        return [f'FAIL {p.parent.name}/{name} (exit {rc})'] + said.split('\n')[:6]
    return []


done, running, left, failed = set(), {}, dict(reads), False
with ThreadPoolExecutor(AT_ONCE) as pool:
    while (left and not failed) or running:
        ready = [] if failed else [n for n in left if done.issuperset(left[n])]
        for n in ready:
            del left[n]
            running[pool.submit(build, n)] = n
        if not running:
            print('FAIL these files import each other: ' + ' '.join(sorted(left)))
            failed = True
            break
        for f in wait(running, return_when=FIRST_COMPLETED).done:
            n = running.pop(f)
            if f.result():
                print('\n'.join(f.result()))
                failed = True
            done.add(n)
if not failed:
    said = subprocess.run(['lean', 'Audit.lean'], cwd=D, env=env, capture_output=True, text=True)
    text = said.stdout + said.stderr
    line = re.search(r'audit: .*', text)
    if said.returncode or 'error' in text or not line:
        print('FAIL audit\n' + '\n'.join(text.split('\n')[:20]))
        failed = True
    else:
        print(line.group(0))
        rows = {n: [] for n in files}
        for row in re.findall(r'^(?:\S+: info: )?ROW (.*)', text, re.M):
            module, rest = row.split('\t', 1)
            rows[module].append(rest)
        got = ''.join('%s\t%d\t%s\n' % (n, len(rows[n]), hashlib.sha256(
            '\n'.join(sorted(rows[n])).encode('utf-8')).hexdigest()) for n in sorted(rows))
        pin = D / 'statements.tsv'
        if '--write' in sys.argv[1:]:
            pin.write_text(got, encoding='utf-8')
        want = pin.read_text(encoding='utf-8') if pin.is_file() else ''
        other = sorted({x.split('\t')[0] for x in set(got.split('\n')) ^ set(want.split('\n'))})
        if other:
            print('FAIL statements: not those of statements.tsv in ' + ', '.join(other))
            failed = True
        else:
            print(f'statements: {sum(map(len, rows.values()))} theorems, definitions, inductive types and constructors, '
                  'those of statements.tsv')
    # the Palomar entries, read as text
    library = {r.split('\t', 1)[0] for v in rows.values() for r in v}
    spaces = {n[:i] for n in library for i, c in enumerate(n) if c == '.'}
    total = 0
    for conf in sorted((D / 'palomar').rglob('comparator.json')):
        e, where = conf.parent, conf.parent.relative_to(D)
        names = [n.split('.', 1)[1] for n in json.loads(conf.read_text(encoding='utf-8'))['theorem_names']]
        stated, proved = ({m.group(1): ' '.join(m.group(2).split()) for m in re.finditer(
            r'^theorem (\S+)((?:(?!\n\S).)*?):=', code((e / f).read_text(encoding='utf-8')), re.M | re.S)}
            for f in ('Challenge.lean', 'Solution.lean'))
        if not names or names != list(stated):
            print(f'FAIL {where}: comparator.json does not name the theorems of the Challenge in their order')
            failed = True
        for n in stated:
            if stated[n] != proved.get(n):
                print(f'FAIL {where}: {n} is not stated in the Solution as in the Challenge')
                failed = True
        used = set(re.findall(r"\bTristar3\.[\w.']*[\w']", code((e / 'Solution.lean').read_text(encoding='utf-8'))))
        for n in sorted(used - library - spaces):
            if n.rsplit('.', 1)[0] in library:  # a field of what the name states
                continue
            print(f'FAIL {where}: the Solution reads {n}, which is no name of the library')
            failed = True
        total += len(names)
    if not failed:
        print(f'palomar: {total} theorems of the two entries, stated alike in the Challenge and the Solution')
print('META LEAN: ' + ('FAILED' if failed else 'ALL GOOD'))
sys.exit(failed)
