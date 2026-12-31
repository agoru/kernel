"""The statements of restated/, on Lean's own terms. Two things are checked.

1. The theorems of the files `Restated<M>.lean` are those of `statements.sha256`, no more and no fewer, each in its module,
   under its name, with its binders in their order (names, kinds and types) and its statement: the pin holds their number and
   the sha256 of their rows in the order of the bytes.
2. Every theorem that is still in those files and is a chain over the eleven lines, or the nine, that binds a letter-free line
   the prelude does not write (the whitelist marks it `eleven`), and every law of the whitelist (`LAWS`), stands in restated/
   under its name in the namespace `Tristar3.Restated`: with its statement, and with its binders, but its letter-free
   lines, in whose place stand, at the first, the lines of the prelude that it binds and those from which the pulls and the
   meet it binds are derived, in the prelude's order and as the prelude writes them.

    python3 -I same_restated.py PIN SCAN... -- RESTATEDSCAN...          the check
    python3 -I same_restated.py --write PIN SCAN... -- RESTATEDSCAN...  PIN written from the scans, then the check

Each SCAN is what `#scanRows` (../axioms/ScanRows.lean) prints for the modules of prelude/, native/, lemmas/ and results/, each
RESTATEDSCAN what it prints for the files `Restated<M>.lean`: one row for each theorem and definition, `ROW module|name`, its
binders `name|k|type`, `=>` and its statement, tab separated. Prints one line and exits 0 when all holds, else a line
`FAIL ...` for each theorem that does not.
"""
import hashlib
import re
import sys

# the letter-free lines of the prelude, in its order
LINES = {
    'pushM': '∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)',
    'pullM': '∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v',
    'sym': '∀ (a b : Word), K a b → K b a',
    'nest': '∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)',
    'tsen': '∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))',
    'trans': '∀ (a b c : Word), K a b → K b c → K a c'}
# the letter-free lines the prelude does not write, each with the lines of the prelude that derive it (`pullF_of`, `pullB_of` of
# prelude/Parts.lean, `meet_of` of prelude/Exchanges.lean)
EARLIER = {
    '∀ (a b u v : Word), K (tri a b u) (tri a b v) → K u v': ('pushM', 'pullM', 'sym', 'nest', 'trans'),
    '∀ (a b u v : Word), K (tri u a b) (tri v a b) → K u v': ('pushM', 'pullM', 'sym', 'tsen', 'trans'),
    '∀ (a b c : Word), K a c → K b c → K a b': ('sym', 'trans')}
SIG = {'Type', 'Word → Word → Word → Word', 'Word → Word → Prop'}
EXCH = re.compile(r"K \(tri ([\w']+) ([\w']+) \(tri \2 \2 \2\)\) \(tri \2 \2 \(tri \2 ([\w']+) \2\)\)$")
TIE = re.compile(r"K [\w'()\s]+$")
BOUND = re.compile(r"∀ \(([\w' ]+) : Word\), (.*)$")
# the laws of whitelist/kernel.toml that bind the pulls or the meet, written again with their tie premises
LAWS = {'Tristar3.Base6.refl', 'Tristar3.Base6.symm', 'Tristar3.Base6.trans', 'Tristar3.Base6.n23',
        'Tristar3.Base6.glue_of', 'Tristar3.Base6.c1_of', 'Tristar3.Base6.c3_of', 'Tristar3.Readings.cong',
        'Tristar3.Base6.exch_of'}


def shape(t):
    """a type `∀ (a b ... : Word), ...` with its words named by their order, so that two writings of one line that
    differ by the names of its words are one; any other type as it stands"""
    m = BOUND.match(t)
    if not m: return t
    num = {x: f'${i}' for i, x in enumerate(m.group(1).split())}
    return f'∀ {len(num)}, ' + re.sub(r"[\w']+", lambda w: num.get(w.group(), w.group()), m.group(2))


LINE_OF = {shape(t): n for n, t in LINES.items()}
EARLIER_OF = {shape(t): e for t, e in EARLIER.items()}


def lines(paths):
    return [r for p in paths for r in open(p, encoding='utf-8').read().split('\n') if r.startswith('ROW ')]


def read(row):
    """(name, binders [(name, k, type)], statement) of a row of the scan"""
    head, *rest = row.split('\t')
    assert rest[-1].startswith('=>'), row[:200]
    return head[len('ROW '):].split('|', 1)[1], [tuple(b.split('|', 2)) for b in rest[:-1]], rest[-1][2:]


def written_again(name, binders, stmt):
    """if the theorem is a chain over the eleven lines, or the nine, that binds a pull or the meet (the whitelist's mark
    `eleven`), or a law with tie premises over them: the binders of the theorem written again over the prelude; else None"""
    if not TIE.match(stmt): return None
    words = {n for n, k, t in binders if t == 'Word'}
    places, need, earlier, letters = [], set(), False, set()
    for i, (n, k, t) in enumerate(binders):
        if t in SIG or t == 'Word': continue
        s = shape(t)
        if s in LINE_OF:
            places.append(i); need.add(LINE_OF[s]); continue
        if s in EARLIER_OF:
            places.append(i); need |= set(EARLIER_OF[s]); earlier = True; continue
        m = EXCH.match(t)
        if not m and name in LAWS and TIE.match(t): continue
        if not m: return None
        trio = set(m.groups())
        if len(trio) != 3 or not trio <= words: return None
        letters |= trio
    if not earlier or len(letters) > 3: return None
    out = []
    for i, b in enumerate(binders):
        if i == places[0]: out += [(n, 'e', LINES[n]) for n in LINES if n in need]
        if i not in places: out.append(b)
    return out


def digest(rows):
    return f"{len(rows)} {hashlib.sha256(''.join(r + chr(10) for r in sorted(rows)).encode()).hexdigest()}\n"


def main(argv):
    write = argv[0] == '--write'
    pin, *argv = argv[write:]
    cut = argv.index('--')
    rows = lines(argv[cut + 1:])
    if write: open(pin, 'w', encoding='utf-8').write(digest(rows))
    bad = 0
    if digest(rows) != open(pin, encoding='utf-8').read():
        print(f'FAIL the {len(rows)} theorems of restated/ are not those of statements.sha256'); bad = 1
    have = {}
    for name, binders, stmt in map(read, rows):
        if name in have or not name.startswith('Tristar3.Restated.'):
            print(f'FAIL {name}: stated twice, or not in the namespace Tristar3.Restated'); bad = 1
        have[name] = binders, stmt
    n = 0
    for name, binders, stmt in map(read, lines(argv[:cut])):
        want = written_again(name, binders, stmt)
        if want is None: continue
        n += 1
        got = have.get('Tristar3.Restated.' + name[len('Tristar3.'):])
        if got is None: print(f'FAIL {name}: no theorem of restated/ writes it again'); bad = 1
        elif got[1] != stmt: print(f'FAIL {name}: the statement in restated/ is not the chain\'s'); bad = 1
        elif got[0] != want:
            print(f'FAIL {name}: the binders in restated/ are not the chain\'s with lines of the prelude in place of the eleven'); bad = 1
    if not bad:
        print(f'statements: the {len(rows)} theorems of statements.sha256, each under its name, with its binders and its '
              f'statement; {n} of them those of a chain over the eleven lines in the other files')
    return bad


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
