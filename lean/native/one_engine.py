"""A chain finder for a law of ties over the ternary word, and a writer of the Lean terms. Read by `gen_one.py`, which
`gen.py` runs; it is no script of its own.

A word is a tree: a leaf is a string (a frame letter x, y, z or a word variable), a node a triple.
A proof is an object P(lhs, rhs, term, deps): `term` is a Lean term of type `R lhs rhs`, and `deps` the
names of the law's rules it applies (through the theorems it cites).

The search runs on the strings of leaves; a found chain is then realized on trees, each re-bracketing a
sequence of nestings at a frame letter (or at any word, with EVERY set).  Nothing found here is
trusted: Lean checks every term.
"""
import collections, itertools

LET = "xyz"
EVERY = False          # nesting at every word (rules tie_N12, tie_N23 with five word arguments)

RULE_ORDER = []        # the law's rules, in the order the variable block declares them
THMS = {}              # name -> Thm


class P:
    __slots__ = ("lhs", "rhs", "term", "deps")

    def __init__(self, lhs, rhs, term, deps):
        self.lhs, self.rhs, self.term, self.deps = lhs, rhs, term, frozenset(deps)


class Thm:
    def __init__(self, name, binders, lhs, rhs, proof, doc=""):
        self.name, self.binders, self.lhs, self.rhs, self.doc = name, binders, lhs, rhs, doc
        self.term = proof.term
        self.deps = tuple(r for r in RULE_ORDER if r in proof.deps)


def is_leaf(t):
    return isinstance(t, str)


def leaves(t):
    if is_leaf(t):
        return (t,)
    return leaves(t[0]) + leaves(t[1]) + leaves(t[2])


def size(t):
    return 1 if is_leaf(t) else size(t[0]) + size(t[1]) + size(t[2])


def lean(t):
    if is_leaf(t):
        return t
    return "(Word.tri %s %s %s)" % (lean(t[0]), lean(t[1]), lean(t[2]))


def comb(seq):
    """the right comb of a sequence of leaves: [l1 l2 [l3 l4 [...]]]"""
    seq = tuple(seq)
    if len(seq) == 1:
        return seq[0]
    return (seq[0], seq[1], comb(seq[2:]))


def lcomb(seq):
    seq = tuple(seq)
    if len(seq) == 1:
        return seq[0]
    return (lcomb(seq[:-2]), seq[-2], seq[-1])


def subst(t, env):
    if is_leaf(t):
        return env.get(t, t)
    return (subst(t[0], env), subst(t[1], env), subst(t[2], env))


def call(name, *args):
    """a rule or a theorem applied to explicit arguments (Lean strings)"""
    if name in THMS:
        th = THMS[name]
        parts = [name, "(R := R)"] + list(th.deps) + list(args)
        deps = th.deps
    else:
        assert name in RULE_ORDER, name
        parts = [name] + list(args)
        deps = (name,)
    return ("(" + " ".join(parts) + ")" if len(parts) > 1 else parts[0]), deps


def refl(t):
    term, deps = call("tie_refl", lean(t))
    return P(t, t, term, deps)


def back(p):
    term, deps = call("tie_back", p.term)
    return P(p.rhs, p.lhs, term, set(deps) | p.deps)


def trans(p, q):
    assert p.rhs == q.lhs, (p.rhs, q.lhs)
    if p.lhs == p.rhs:
        return q
    if q.lhs == q.rhs:
        return p
    term, deps = call("tie_trans", p.term, q.term)
    return P(p.lhs, q.rhs, term, set(deps) | p.deps | q.deps)


def chain(ps, start):
    out = None
    for p in ps:
        out = p if out is None else trans(out, p)
    return out if out is not None else refl(start)


def at(tree, path, p):
    """p : R s s', read inside `tree` at `path` (where tree has s)"""
    if not path:
        return p
    i = path[0]
    inner = at(tree[i], path[1:], p)
    a, b, c = tree
    if i == 0:
        term, deps = call("tie_c1", lean(b), lean(c), inner.term)
        return P((inner.lhs, b, c), (inner.rhs, b, c), term, set(deps) | inner.deps)
    if i == 1:
        term, deps = call("tie_c2", lean(a), lean(c), inner.term)
        return P((a, inner.lhs, c), (a, inner.rhs, c), term, set(deps) | inner.deps)
    term, deps = call("tie_c3", lean(a), lean(b), inner.term)
    return P((a, b, inner.lhs), (a, b, inner.rhs), term, set(deps) | inner.deps)


def get(tree, path):
    for i in path:
        tree = tree[i]
    return tree


def put(tree, path, sub):
    if not path:
        return sub
    i = path[0]
    l = list(tree)
    l[i] = put(tree[i], path[1:], sub)
    return tuple(l)


def nest_ok(c):
    return EVERY or (is_leaf(c) and c in LET)


def nrule(kind, c, args):
    """the nesting rule of a kind ('N12' or 'N23') at the word c, applied"""
    if EVERY:
        a, b, d, e = args
        return call("tie_" + kind, lean(a), lean(b), lean(c), lean(d), lean(e))
    return call("tie_%s_%s" % (kind, c), *[lean(v) for v in args])


def top_moves(n):
    """the nestings at the root of n: pairs (new tree, proof)"""
    if is_leaf(n):
        return
    A, B, C = n
    if not is_leaf(A) and nest_ok(A[2]):
        a, b, c = A
        new = (a, (b, c, B), C)
        term, deps = nrule("N12", c, (a, b, B, C))
        yield new, P(n, new, term, deps)
    if not is_leaf(B) and nest_ok(B[1]):
        b, c, d = B
        new = ((A, b, c), d, C)
        term, deps = nrule("N12", c, (A, b, d, C))
        yield new, back(P(new, n, term, deps))
        new = (A, b, (c, d, C))
        term, deps = nrule("N23", c, (A, b, d, C))
        yield new, P(n, new, term, deps)
    if not is_leaf(C) and nest_ok(C[0]):
        c, d, e = C
        new = (A, (B, c, d), e)
        term, deps = nrule("N23", c, (A, B, d, e))
        yield new, back(P(new, n, term, deps))


def paths(t, pre=()):
    yield pre, t
    if not is_leaf(t):
        for i in range(3):
            yield from paths(t[i], pre + (i,))


def nmoves(t):
    for path, sub in paths(t):
        for new, p in top_moves(sub):
            yield put(t, path, new), (path, p)


def _bfs_trees(start, goal_fn, cap=400000):
    prev = {start: None}
    q = collections.deque([start])
    while q:
        t = q.popleft()
        if goal_fn(t):
            steps = []
            cur = t
            while prev[cur] is not None:
                p, step = prev[cur]
                steps.append((p, step))
                cur = p
            steps.reverse()
            out = []
            for src, (path, pr) in steps:
                out.append(at(src, path, pr))
            return t, chain(out, start)
        for new, step in nmoves(t):
            if new not in prev:
                prev[new] = (t, step)
                q.append(new)
                if len(prev) > cap:
                    return None, None
    return None, None


def rebracket(t1, t2):
    assert leaves(t1) == leaves(t2), (leaves(t1), leaves(t2))
    t, p = _bfs_trees(t1, lambda t: t == t2)
    if t is None:
        raise ValueError("no re-bracketing from %s to %s" % (lean(t1), lean(t2)))
    return p


def find_sub(t, off, sub, pre=(), start=0):
    """the path of the subtree `sub` of t whose first leaf is leaf number `off`, or None"""
    if start == off and t == sub:
        return pre
    if is_leaf(t):
        return None
    s = start
    for i in range(3):
        n = size(t[i])
        if s <= off < s + n:
            return find_sub(t[i], off, sub, pre + (i,), s)
        s += n
    return None


def rebracket_to(t, off, sub):
    """re-bracket t until `sub` is the subtree at leaf `off`: (proof, new tree, path)"""
    got, p = _bfs_trees(t, lambda u: find_sub(u, off, sub) is not None)
    if got is None:
        return None
    return p, got, find_sub(got, off, sub)


class Entry:
    """a tie usable as a step: two tree patterns over its parameters, and the proof of an instance"""

    def __init__(self, name, lhs, rhs, params, mk):
        self.name, self.lhs, self.rhs, self.params, self.mk = name, lhs, rhs, tuple(params), mk
        self.ll, self.rl = leaves(lhs), leaves(rhs)

    def inst(self, env):
        return self.mk(env)


def entry_of(name, params, lhs, rhs):
    """the entry of a rule or theorem `name` with explicit word arguments `params`"""
    def mk(env):
        term, deps = call(name, *[lean(env[p]) for p in params])
        return P(subst(lhs, env), subst(rhs, env), term, deps)
    return Entry(name, lhs, rhs, params, mk)


def hyp_entry(name, lhs, rhs):
    return Entry(name, lhs, rhs, (), lambda env: P(lhs, rhs, name, ()))


def match(pat, s, k, params):
    """match the leaves pattern `pat` on the string s at k (a parameter reads one symbol): env or None"""
    if k + len(pat) > len(s):
        return None
    env = {}
    for i, a in enumerate(pat):
        b = s[k + i]
        if a in params:
            if env.setdefault(a, b) != b:
                return None
        elif a != b:
            return None
    return env


def neighbours(s, db):
    for e in db:
        for (src, dst, fwd) in ((e.ll, e.rl, True), (e.rl, e.ll, False)):
            for k in range(len(s) - len(src) + 1):
                env = match(src, s, k, e.params)
                if env is None:
                    continue
                if any(p not in env for p in e.params):
                    continue
                t = s[:k] + tuple(env.get(a, a) for a in dst) + s[k + len(src):]
                yield t, (e, k, tuple(sorted(env.items())), fwd)


def search(s, t, db, cap=300000):
    """a shortest chain of steps from the string s to the string t, or None (two-sided search)"""
    s, t = tuple(s), tuple(t)
    if s == t:
        return []
    prev = [{s: None}, {t: None}]
    front = [[s], [t]]
    total = 2
    while front[0] and front[1]:
        side = 0 if len(front[0]) <= len(front[1]) else 1
        nxt = []
        for u in front[side]:
            for v, step in neighbours(u, db):
                if v in prev[side]:
                    continue
                prev[side][v] = (u, step)
                nxt.append(v)
                total += 1
                if v in prev[1 - side]:
                    return _join(prev, v)
        front[side] = nxt
        if total > cap:
            return None
    return None


def _join(prev, mid):
    left = []
    cur = mid
    while prev[0][cur] is not None:
        u, step = prev[0][cur]
        left.append((u, step, cur))
        cur = u
    left.reverse()
    right = []
    cur = mid
    while prev[1][cur] is not None:
        u, (e, k, env, fwd) = prev[1][cur]
        right.append((cur, (e, k, env, not fwd), u))
        cur = u
    return left + right


def realize(steps, t_start, t_goal):
    """the chain of string steps as a proof from the tree t_start to the tree t_goal"""
    cur = t_start
    out = []
    for (u, (e, k, env, fwd), v) in steps:
        env = dict(env)
        pi = e.inst(env)
        if not fwd:
            pi = back(pi)
        got = rebracket_to(cur, k, pi.lhs)
        if got is None:
            raise ValueError("cannot bring %s to offset %d of %s" % (lean(pi.lhs), k, lean(cur)))
        pr, mid, path = got
        out.append(pr)
        out.append(at(mid, path, pi))
        cur = put(mid, path, pi.rhs)
        assert leaves(cur) == tuple(v), (leaves(cur), v)
    out.append(rebracket(cur, t_goal))
    return chain(out, t_start)


def wrap(t, w):
    for side, a in w:
        t = (a, a, t) if side == "F" else (t, a, a)
    return t


def pull(p, w):
    """the pull-backs of the wrapper w, outermost last, applied to p"""
    for side, a in reversed(w):
        name = "tie_pb%s_%s" % (side, a)
        term, deps = call(name, p.term)
        inner_l = p.lhs[2] if side == "F" else p.lhs[0]
        inner_r = p.rhs[2] if side == "F" else p.rhs[0]
        p = P(inner_l, inner_r, term, set(deps) | p.deps)
    return p


def prove(t1, t2, db, pulls=(), depth=3, cap=300000, verbose=False):
    """R t1 t2 by a chain of db steps, under up to `depth` pull-backs of `pulls`"""
    for d in range(depth + 1):
        for w in itertools.product(pulls, repeat=d):
            # one order of each multiset: behind first (inner), then in front
            if list(w) != sorted(w, key=lambda sa: (sa[0] != "B", sa[1])):
                continue
            a, b = wrap(t1, w), wrap(t2, w)
            steps = search(leaves(a), leaves(b), db, cap)
            if steps is None:
                continue
            try:
                p = realize(steps, a, b)
            except ValueError as ex:
                if verbose:
                    print("   realize failed under", w, ex)
                continue
            if verbose:
                print("   found under", "".join(s + l for s, l in w) or "no pull-back", "in", len(steps), "steps:",
                      " ".join(st[1][0].name for st in steps))
            return pull(p, w)
    return None


# ---------------------------------------------------------------------------------------------------------
# writing Lean

def binder_text(binders):
    return " ".join(binders)


def theorem_text(th):
    out = []
    if th.deps:
        out.append("include " + " ".join(th.deps) + " in")
    if th.doc:
        out.append("/-- " + th.doc + " -/")
    b = binder_text(th.binders)
    out.append("theorem %s%s :\n    R %s\n      %s :=\n  %s" % (th.name, (" " + b) if b else "", lean(th.lhs), lean(th.rhs), th.term))
    return "\n".join(out) + "\n"


def add(name, binders, lhs, rhs, proof, doc=""):
    assert proof.lhs == lhs and proof.rhs == rhs, (name, lean(proof.lhs), lean(lhs), lean(proof.rhs), lean(rhs))
    th = Thm(name, binders, lhs, rhs, proof, doc)
    THMS[name] = th
    return th
