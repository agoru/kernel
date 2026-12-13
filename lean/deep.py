"""The deep audit: what each theorem rests on, a report for every folder.

    bash lean/check.sh WORK && python3 -I lean/deep.py WORK [OUT.tsv]

It reads the modules that `check.sh` built in WORK (default /tmp/kernel-lean-check), with `axioms/AuditDeep.lean`, which
marks every theorem by what it rests on through every constant it uses (the marks are defined in that file's header):
a recursor, `Nat` or `List`, a one-step inductive type, an abstract carrier with its unary maps or its pair join, a
least predicate classed one-step there (counting the premises of a clause as written), an empty quantifier, and the
leastness of a least predicate used (a tie, a word induction, a one-step induction, a case analysis). The groups of
modules are those of the audit files (`axioms/Audit*.lean`), read with `#deep` in place of `#audit`.

It prints, per folder, the theorems and how many carry each mark, and the core: the theorems that rest on none of
REC, NAT, STEP, MAPS, PAIR, CARRIER, ONESTEP, EMPTY, LO (no recursor, no number, no one step, no carrier, no empty
quantifier), and among them those that use no leastness but case analysis (no LT, no LP). With OUT.tsv it writes one
line per theorem: folder, module, name, direct marks, all marks; and one line per least predicate: its kind.

`check.sh` itself gates on the marks REC to EMPTY for `ternary/` and `letters/` (`axioms/Core.lean`); this report reads
every folder, `steps/` and `bridge/` too.

Lean 4.35.0: ~/.lean/lean-4.35.0-linux/bin if present, else `lean` on PATH. Nothing in `lean/` is changed.
"""
import glob, os, re, shutil, subprocess, sys
from collections import defaultdict

D = os.path.dirname(os.path.abspath(__file__))
W = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else '/tmp/kernel-lean-check')
OUT = sys.argv[2] if len(sys.argv) > 2 else None
LEAN = (os.path.expanduser('~/.lean/lean-4.35.0-linux/bin/lean')
        if os.path.exists(os.path.expanduser('~/.lean/lean-4.35.0-linux/bin/lean')) else shutil.which('lean') or 'lean')
FOLDERS = ['ternary', 'steps', 'letters', 'bridge']
STEPLIKE = {'REC', 'NAT', 'STEP', 'MAPS', 'PAIR', 'CARRIER', 'ONESTEP', 'EMPTY', 'LO'}


def main():
    if not (os.path.exists(LEAN) or shutil.which(LEAN)):
        sys.exit('no Lean 4.35.0: neither in ~/.lean/lean-4.35.0-linux nor on PATH')
    folder_of = {}
    for f in FOLDERS:
        for p in glob.glob(os.path.join(D, f, '*.lean')):
            folder_of[os.path.basename(p)[:-5]] = f
    out = os.path.join(W, 'deep')
    os.makedirs(out, exist_ok=True)
    lp = ':'.join([out] + [os.path.join(W, f) for f in FOLDERS])
    env = dict(os.environ, LEAN_PATH=lp)
    p = subprocess.run([LEAN, '-o', os.path.join(out, 'AuditDeep.olean'), 'AuditDeep.lean'],
                       cwd=os.path.join(D, 'axioms'), env=env, capture_output=True, text=True)
    if p.returncode:
        sys.exit('AuditDeep.lean failed:\n' + (p.stdout + p.stderr)[-3000:])
    rows, least = {}, {}
    for a in sorted(glob.glob(os.path.join(D, 'axioms', 'Audit*.lean'))):
        if a.endswith(('AuditCmd.lean', 'AuditDeep.lean')):
            continue
        t = open(a).read().replace('import AuditCmd', 'import AuditDeep')
        t = re.sub(r'^#audit(?:Bridge)? ', '#deep ', t, flags=re.M)
        t = re.sub(r'^#shape [^\n]*(?:\n  [^\n]*)*\n?', '', t, flags=re.M)   # the shape command is check.sh's, not deep's
        name = 'Deep' + os.path.basename(a)[len('Audit'):]
        open(os.path.join(out, name), 'w').write(t)
        p = subprocess.run([LEAN, name], cwd=out, env=env, capture_output=True, text=True)
        if p.returncode:
            sys.exit(f'{name} failed:\n' + (p.stdout + p.stderr)[-3000:])
        for m in re.finditer(r'^DEEP\|([^|]+)\|([^|]+)\|([^|]+)\|([^|\s]+)', p.stdout, re.M):
            rows[(m.group(1), m.group(2))] = (m.group(3), m.group(4))
        for m in re.finditer(r'^LEAST\|([^|]+)\|([^|]+)\|([^|\s]+)', p.stdout, re.M):
            least[(m.group(1), m.group(2))] = m.group(3)
    per = defaultdict(lambda: defaultdict(int))
    for (mod, n), (d, a) in rows.items():
        f = folder_of.get(mod, '?')
        marks = set(a.split(',')) - {'-'}
        per[f]['theorems'] += 1
        for k in marks:
            per[f][k] += 1
        if not marks & STEPLIKE:
            per[f]['core'] += 1
            if not marks & {'LT', 'LP'}:
                per[f]['core, no LT/LP'] += 1
    cols = ['theorems', 'REC', 'NAT', 'STEP', 'MAPS', 'PAIR', 'CARRIER', 'ONESTEP', 'EMPTY', 'LO', 'LT', 'LP', 'LC', 'core',
            'core, no LT/LP']
    print(f'{"folder":9}' + ''.join(f'{c:>16}' if c.startswith('core,') else f'{c:>9}' for c in cols))
    for f in FOLDERS:
        if f in per:
            print(f'{f:9}' + ''.join(f'{per[f][c]:>16}' if c.startswith('core,') else f'{per[f][c]:>9}' for c in cols))
    kinds = defaultdict(list)
    for (mod, n), k in sorted(least.items()):
        kinds[k].append(f'{folder_of.get(mod, "?")}/{n.split(".")[-1]}')
    for k in ('LO', 'LP', 'LT', 'LC'):
        print(f'least predicates {k}: {len(kinds[k])}')
    if OUT:
        with open(OUT, 'w') as o:
            o.write('kind\tfolder\tmodule\tname\tdirect\tall\n')
            for (mod, n), (d, a) in sorted(rows.items()):
                o.write(f'theorem\t{folder_of.get(mod, "?")}\t{mod}\t{n}\t{d}\t{a}\n')
            for (mod, n), k in sorted(least.items()):
                o.write(f'least\t{folder_of.get(mod, "?")}\t{mod}\t{n}\t{k}\t{k}\n')


if __name__ == '__main__':
    main()
