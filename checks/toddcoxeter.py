"""Coset enumeration on two generators for the checks (a library, not a check; standard library only).

A word is a list of generator indices: 0 = s, 1 = s^-1, 2 = t, 3 = t^-1; the inverse of g is g ^ 1. The enumeration is
Todd-Coxeter on the trivial subgroup in the Hazelgrove-Leech-Trotter order, with coincidences processed by union-find
(Holt, Eick and O'Brien, Handbook of computational group theory, section 5.1, recalled;
https://doi.org/10.1201/9781420035216). A table is four columns: the image of each element under s, s^-1, t, t^-1
acting on the right. What each part proves:
  - the enumeration gives the upper bound: every coset it defines is reached by a word and two cosets are identified
    only when the relators force it, so the group has at most as many elements as the table (the standard property
    of HLT with coincidence handling, recalled from the source above);
  - `certify` checks the table and gives the lower bound: complete, each entry's inverse the entry back, every relator
    returning at every element, and the two permutations generating exactly as many permutations as the table has
    elements. So the group maps onto a regular permutation group on the table's elements, and has at least as many
    elements. It does not give the upper bound: the table of a proper quotient also passes it (the 12 elements of
    <s, t | sts = tst, s^3, (st)^3> pass it against sts = tst and s^3 alone, a group of 24).
  The two together give the order. Products of permutations start from the first letter's permutation, never from
the identity map."""

GEN = {'s': 0, 'S': 1, 't': 2, 'T': 3}


def w(text):
    return [GEN[c] for c in text]


def inv(word):
    return [g ^ 1 for g in reversed(word)]


def power(word, n):
    """word n times, n != 0; a negative n is the inverse -n times"""
    assert n != 0
    return word * n if n > 0 else inv(word) * (-n)


def reduce(word):
    """free and cyclic reduction (the normal closure is unchanged)"""
    out = []
    for g in word:
        if out and out[-1] == g ^ 1:
            out.pop()
        else:
            out.append(g)
    while len(out) >= 2 and out[0] == out[-1] ^ 1:
        out = out[1:-1]
    return out


def enumerate_cosets(rels, limit=3_000_000):
    """Todd-Coxeter (HLT) on the trivial subgroup. Returns (table, rels reduced); table[g][c] is c . g."""
    rels = [reduce(r) for r in rels]
    rels = [r for r in rels if r]
    T = [[-1], [-1], [-1], [-1]]
    p = [0]

    def rep(c):
        r = c
        while p[r] != r:
            r = p[r]
        while p[c] != r:
            p[c], c = r, p[c]
        return r

    def merge(k, l, q):
        k, l = rep(k), rep(l)
        if k == l:
            return
        if k > l:
            k, l = l, k
        p[l] = k
        q.append(l)

    def coincidence(a, b):
        q = []
        merge(a, b, q)
        i = 0
        while i < len(q):
            e = q[i]
            i += 1
            for x in range(4):
                f = T[x][e]
                if f >= 0:
                    xi = x ^ 1
                    T[xi][f] = -1
                    e1, f1 = rep(e), rep(f)
                    if T[x][e1] >= 0:
                        merge(f1, T[x][e1], q)
                    elif T[xi][f1] >= 0:
                        merge(e1, T[xi][f1], q)
                    else:
                        T[x][e1] = f1
                        T[xi][f1] = e1

    def define(c, x):
        n = len(p)
        if n >= limit:
            raise RuntimeError('coset limit reached')
        p.append(n)
        for col in T:
            col.append(-1)
        T[x][c] = n
        T[x ^ 1][n] = c

    def scan_and_fill(c, r):
        f, i, b, j = c, 0, c, len(r) - 1
        while True:
            while i <= j and T[r[i]][f] >= 0:
                f = T[r[i]][f]
                i += 1
            if i > j:
                if f != b:
                    coincidence(f, b)
                return
            while j >= i and T[r[j] ^ 1][b] >= 0:
                b = T[r[j] ^ 1][b]
                j -= 1
            if j < i:
                coincidence(f, b)
                return
            if i == j:
                T[r[i]][f] = b
                T[r[i] ^ 1][b] = f
                return
            define(f, r[i])

    c = 0
    while c < len(p):
        if p[c] == c:
            for r in rels:
                scan_and_fill(c, r)
                if p[c] != c:
                    break
            if p[c] == c:
                for x in range(4):
                    if T[x][c] < 0:
                        define(c, x)
        c += 1
    live = [k for k in range(len(p)) if p[k] == k]
    num = {k: i for i, k in enumerate(live)}
    return [[num[T[x][k]] for k in live] for x in range(4)], rels


def perm(table, word):
    """the permutation of the elements by WORD (acting on the right), from its first letter"""
    q = list(table[word[0]])
    for g in word[1:]:
        col = table[g]
        q = [col[i] for i in q]
    return tuple(q)


def closure(table):
    """every permutation written by the two generators s, t (products of their permutations, from the generators)"""
    gens = [tuple(table[0]), tuple(table[2])]
    seen = set(gens)
    todo = list(gens)
    n = len(table[0])
    while todo:
        q = todo.pop()
        for g in gens:
            h = tuple(g[i] for i in q)
            if h not in seen:
                seen.add(h)
                todo.append(h)
                if len(seen) > n:
                    return seen
    return seen


def certify(table, rels):
    """complete, inverse-consistent, every relator returns at every element, the action regular: the group maps onto
    a regular permutation group on the table's elements, so it has at least as many (a lower bound only)"""
    n = len(table[0])
    if any(not 0 <= table[x][k] < n for x in range(4) for k in range(n)):
        return False
    if any(table[x ^ 1][table[x][k]] != k for x in range(4) for k in range(n)):
        return False
    for r in rels:
        if r and any(v != k for k, v in enumerate(perm(table, r))):
            return False
    return len(closure(table)) == n


def cycle_lengths(q):
    n = len(q)
    done = [False] * n
    lens = []
    for i in range(n):
        if not done[i]:
            k, j = 0, i
            while not done[j]:
                done[j] = True
                j = q[j]
                k += 1
            lens.append(k)
    return lens


def order(q):
    """the order of an element of a regular permutation group: its cycles all have one length"""
    lens = set(cycle_lengths(q))
    assert len(lens) == 1, 'a regular action has cycles of one length'
    return lens.pop()
