"""The plain writing of the act, for the generators of lean/: trees, psi, the free model, and proofs of ties.

A tree is a leaf (a letter `x`, `y`, `z`, `A`, `B`, `C`, or a variable: any other name) or an act (u, c, v). The plain
reading of a tree is its leaves in order: every place read alike. The starred writing (`bridge/Starred3.lean`) reads
the middle place through the duality (reversed, `x <-> z`, `A <-> B`); psi is the map with plain(psi(t)) = starred(t):

    psi(leaf) = leaf,  psi([u c v]) = [psi(u) mirror(psi(c)) psi(v)],
    mirror(letter) = its dual,  mirror([a b c]) = [mirror(c) mirror(b) mirror(a)].

A variable in a middle place is read as itself under mirror: its mirror is again any word, so a statement that holds at
every word holds at the mirrors, as long as the variable stands in middle places only; a variable that stands both
inside and outside a middle place takes its mirror through a hypothesis `TDual w w'`. psi stays here, in Python: in
Lean it would need, at each subword, its image and its image's mirror at once.

The free model: the rows of letters, with M's ties yx ~ xz ~ zy at any two adjacent letters; variables stay in place.
A proof of a tie between two trees: each brought to its right comb by the nesting tie (`flatten`), the combs joined by
a shortest chain of moves of M, each move one clause of the tie."""
import re
from collections import deque

PAIRS = ('yx', 'xz', 'zy')
DUAL = {'x': 'z', 'z': 'x', 'y': 'y', 'A': 'B', 'B': 'A', 'C': 'C'}


# ---- trees
def lean(t, tri='Word.tri'):
    if isinstance(t, str):
        return t if t not in 'ABC' or len(t) != 1 else f'Word.{t}'
    return f'({tri} {lean(t[0], tri)} {lean(t[1], tri)} {lean(t[2], tri)})'


def leaves(t):
    return [t] if isinstance(t, str) else leaves(t[0]) + leaves(t[1]) + leaves(t[2])


def comb(ls):
    assert len(ls) % 2 == 1
    t = ls[-1]
    for i in range(len(ls) - 3, -1, -2):
        t = (ls[i], ls[i + 1], t)
    return t


def mirror(t):
    if isinstance(t, str):
        return DUAL.get(t, t)
    return (mirror(t[2]), mirror(t[1]), mirror(t[0]))


def psi(t):
    if isinstance(t, str):
        return t
    return (psi(t[0]), mirror(psi(t[1])), psi(t[2]))


def letters_of(t):
    """the row of a tree, letters mapped to x, y, z (A, C, B are x, y, z in the frame (A, C, B))"""
    m = {'A': 'x', 'C': 'y', 'B': 'z'}
    return [m.get(l, l) for l in leaves(t)]


# ---- parsing `(Word.tri a b c)` / `(tri a b c)` terms of a Lean statement
def tokens(s):
    return re.findall(r'\(|\)|[^\s()]+', s)


def parse(toks, i=0):
    """a term at toks[i]: a name, or `( tri a b c )`; returns (tree, next index)"""
    if toks[i] == '(':
        head = toks[i + 1]
        assert head.endswith('tri'), toks[i:i + 6]
        a, j = parse(toks, i + 2)
        b, j = parse(toks, j)
        c, j = parse(toks, j)
        assert toks[j] == ')'
        return (a, b, c), j + 1
    name = toks[i]
    if name.startswith('Word.'):
        name = name[len('Word.'):]
    return name, i + 1


def tie_sides(stmt, tie):
    """the two words of the conclusion `tie x y z u v` of a statement"""
    toks = tokens(stmt)
    k = max(i for i, t in enumerate(toks) if t == tie)
    j = k + 1
    frame = []
    for _ in range(3):
        f, j = parse(toks, j)
        frame.append(f)
    u, j = parse(toks, j)
    v, j = parse(toks, j)
    return frame, u, v


# ---- the free model
def moves(w):
    for i in range(len(w) - 1):
        p = w[i] + w[i + 1]
        if p in PAIRS:
            for q in PAIRS:
                if q != p:
                    yield i, p, q, w[:i] + [q[0], q[1]] + w[i + 2:]


def chain(u, v):
    u, v = tuple(u), tuple(v)
    prev, dq = {u: None}, deque([u])
    while dq:
        w = dq.popleft()
        if w == v:
            break
        for i, p, q, w2 in moves(list(w)):
            w2 = tuple(w2)
            if w2 not in prev:
                prev[w2] = (w, i, p, q)
                dq.append(w2)
    if v not in prev:
        return None
    out, w = [], v
    while prev[w] is not None:
        w0, i, p, q = prev[w]
        out.append((list(w0), i, p, q))
        w = w0
    return out[::-1]


def tied(t1, t2):
    return chain(letters_of(t1), letters_of(t2)) is not None


# ---- proofs
class Names:
    def __init__(self, T='TTie', trans='ttrans', back='tback', push='tpush', bpair='tbpair', lift='tlift',
                 n23='tN23', F='tF', B='tB', refl='trefl', tri='Word.tri'):
        self.__dict__.update(locals())


def push(term, k, N):
    for _ in range(k):
        term = f'({N.push} {term})'
    return term


def flatten(t, N, depth=0):
    steps = []
    while not isinstance(t, str):
        a, b, c = t
        if not isinstance(a, str):
            a1, a2, a3 = a
            steps.append(push(f'({N.lift} {lean(a1, N.tri)} {lean(a2, N.tri)} {lean(a3, N.tri)} {lean(b, N.tri)} '
                              f'{lean(c, N.tri)})', depth, N))
            t = (a1, a2, (a3, b, c))
        elif not isinstance(b, str):
            b1, b2, b3 = b
            steps.append(push(f'({N.n23} {lean(a, N.tri)} {lean(b1, N.tri)} {lean(b2, N.tri)} {lean(b3, N.tri)} '
                              f'{lean(c, N.tri)})', depth, N))
            t = (a, b1, (b2, b3, c))
        else:
            steps += flatten(c, N, depth + 1)
            break
    return steps


def step(i, p, q, row, names_row, N):
    n = len(row)
    if i % 2 == 0:
        return push(f'({N.F}_{p}_{q} _)', i // 2, N)
    if i == n - 2:
        return push(f'({N.B}_{p}_{q} {names_row[n - 3]})', (n - 3) // 2, N)
    return push(f'({N.bpair} ({N.B}_{p}_{q} {names_row[i - 1]}))', (i - 1) // 2, N)


def proof(lhs, rhs, N):
    """a Lean term proving `N.T x y z lhs rhs`, or None if the rows are not tied in the free model"""
    rows = chain(letters_of(lhs), letters_of(rhs))
    if rows is None:
        return None
    ll = leaves(lhs)
    # the names of the leaves along the chain: letters follow the row, variables stay
    inv = {'x': 'x', 'y': 'y', 'z': 'z'}
    frame_abc = any(l in 'ABC' for l in ll if len(l) == 1)
    back = {'x': 'Word.A', 'y': 'Word.C', 'z': 'Word.B'} if frame_abc else inv
    mv = []
    for (w0, i, p, q) in rows:
        names_row = [back.get(c, c) for c in w0]
        mv.append(step(i, p, q, w0, names_row, N))
    terms = flatten(lhs, N) + mv + [f'({N.back} {s})' for s in reversed(flatten(rhs, N))]
    if not terms:
        return f'{N.refl} _'
    out = terms[-1][1:-1] if terms[-1].startswith('(') else terms[-1]
    for t in reversed(terms[:-1]):
        out = f'{N.trans} {t}\n    ({out})'
    return out


def wrapdoc(doc, width=120):
    words, lines, cur = doc.split(), [], '/--'
    for w in words:
        if len(cur) + 1 + len(w) > width:
            lines.append(cur); cur = w
        else:
            cur = cur + ' ' + w
    cur += ' -/'
    if len(cur) > width:
        lines.append(cur[:-3].rstrip()); cur = '-/'
    lines.append(cur)
    return '\n'.join(lines)
