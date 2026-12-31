"""The Palomar entries of this project, read against the Lean.

    python3 -I palomar/entries.py SCAN...    from the Lean folder, on the scans that ../check.sh makes

An entry is a Challenge, which states its theorems, a Solution, which proves each by a theorem of the library, and
comparator.json, which names them. Here they are read as text and not built. The three files of an entry name the same
theorems in the same order, and the Challenge and the Solution state each alike, word for word. Each is the statement of
the library's theorem that proves it, applied to its binders in their order: the same binders, each of the same type, and
the same conclusion, as Lean printed them in a scan. So a theorem of the library that is renamed, dropped or stated
otherwise is seen here, with no build of the entries.
"""
import json
import pathlib
import re
import sys

D = pathlib.Path(__file__).resolve().parent
bad = []


def flat(s):
    return ' '.join(s.split())


def binders(s):
    """the binders at the head of s, each (name, type), and what follows them"""
    out, s = [], flat(s)
    while s[:1] and s[0] in '({':
        depth = 0
        for i, c in enumerate(s):
            depth += (c in '({') - (c in ')}')
            if depth == 0:
                break
        names, type_ = s[1:i].split(' : ', 1)
        out += [(n, type_) for n in names.split()]
        s = s[i + 1:].strip()
    return out, s


def theorems(path):
    """the theorems of a file, in order: name, binders (those included and its own), conclusion, proof"""
    text = re.sub(r'/-.*?-/', '', path.read_text(encoding='utf-8'), flags=re.S)
    types, inside, once, out = {}, [], [], []
    for m in re.finditer(r'^(variable|include|section|end|theorem)\b(.*?)(?=^\S|\Z)', text, re.M | re.S):
        word, rest = m.group(1), m.group(2).strip()
        if word == 'variable':
            types.update(binders(rest)[0])
        elif word == 'section':
            inside = []
        elif word == 'end':
            inside = []
        elif word == 'include' and rest.endswith(' in'):
            once = rest.split()[:-1]
        elif word == 'include':
            inside = rest.split()
        elif word == 'theorem':
            name, rest = re.match(r'(\S+)(.*)', rest, re.S).groups()
            head, proof = flat(rest).split(' :=', 1)
            own, conclusion = binders(head)
            given = {n: types[n] for n in ['Word'] + (once or inside)}
            out.append((name, dict(given, **dict(own)), conclusion.removeprefix(': '), proof))
            once = []
    return out


rows = {}
for f in sys.argv[1:]:
    for line in open(f, encoding='utf-8'):
        if line.startswith('ROW '):
            head, *fields = line[4:].rstrip('\n').split('\t')
            rows[head.split('|', 1)[1]] = [tuple(x.split('|', 2)[::2]) for x in fields[:-1]], fields[-1][2:]
count = 0
for conf in sorted(D.rglob('comparator.json')):
    where = conf.parent.relative_to(D.parent)
    names = [n.split('.', 1)[1] for n in json.loads(conf.read_text(encoding='utf-8'))['theorem_names']]
    stated, proved = theorems(conf.parent / 'Challenge.lean'), theorems(conf.parent / 'Solution.lean')
    if not names or names != [t[0] for t in stated] or names != [t[0] for t in proved]:
        bad.append(f'{where}: the three files do not name the same theorems in the same order')
        continue
    for (n, *said, _), (_, given, conclusion, proof) in zip(stated, proved):
        count += 1
        lib, *args = proof.split()
        lib = lib.removeprefix('@')
        if said != [given, conclusion]:
            bad.append(f'{where}: {n} is stated otherwise in the Solution')
        elif lib not in rows:
            bad.append(f'{where}: {n} is proved by {lib}, which is no theorem of the library')
        elif (dict(rows[lib][0]), rows[lib][1]) != (given, conclusion) or args != [b[0] for b in rows[lib][0]]:
            bad.append(f'{where}: {n} is not the statement of {lib}')
print('\n'.join('FAIL ' + b for b in bad[:20]) if bad else
      f'{count} theorems of the Palomar entries, each the statement of the theorem of the library that proves it')
sys.exit(bool(bad))
