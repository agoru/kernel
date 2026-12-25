"""The insertion normal form of M, checked exactly (python3 -I insert3.py 11).
The insertion of a load into a normal form of M = <x,y,z | yx = xz = zy>, delta = yx, centre in front.
A normal form is (j, c): j steps of the centre in front of a chain c (a string with no consecutive writing of delta),
c possibly absent when j >= 1. theta: x->y, y->z, z->x, so that a delta = delta theta(a).
Checks, exact over all strings of 1..L generators:
 (1) each writing a1 a2 of delta inserted into (j, c) gives (j+1, c);
 (2) NF is constant along every move of the presentation (so on elements of M);
 (3) NF of the string of a normal form is that normal form;
 (4) the values of NF at length n number 2^(n+1)-1 (the number of elements of M of length n, which is computed by
     union-find in classes.py K2s; with (2) the values are then the elements);
 (5) ins(a, .) is injective on normal forms of each length (read as left cancellation by a load once the values are
     the elements, as in (4)).
It does not check that each string is tied to its normal form's string: that the normal form is one per class is
checked by union-find in classes.py K11, to 12 letters."""
import itertools, sys
L = int(sys.argv[1]) if len(sys.argv) > 1 else 11
W = {('y','x'), ('x','z'), ('z','y')}
th = {'x':'y', 'y':'z', 'z':'x'}
def thj(a, j):
    for _ in range(j % 3): a = th[a]
    return a
def ins(a, n):
    j, c = n
    b = thj(a, j)
    if c and (b, c[0]) in W: return (j + 1, c[1:])
    return (j, (b,) + c)
def NF(s):
    n = (0, (s[-1],))
    for a in reversed(s[:-1]): n = ins(a, n)
    return n
def chain(c): return all((c[i], c[i+1]) not in W for i in range(len(c) - 1))
def normals(n):
    for j in range(0, n // 2 + 1):
        m = n - 2 * j
        if m == 0:
            yield (j, ())
            continue
        for c in itertools.product('xyz', repeat=m):
            if chain(c): yield (j, c)
ok = True
for n in range(1, L + 1):
    N = list(normals(n - 2)) if n >= 3 else []
    for nf in N:  # (1)
        for a1, a2 in W:
            if ins(a1, ins(a2, nf)) != (nf[0] + 1, nf[1]): ok = False; print('fail 1', nf, a1, a2)
    for j in range(1, n // 2 + 1):  # (1) at a normal string with no chain
        for a1, a2 in W:
            if 2 * j + 2 == n and ins(a1, ins(a2, (j, ()))) != (j + 1, ()): ok = False; print('fail 1b', j, a1, a2)
    vals = set(); moves = 0
    nfs = {s: NF(s) for s in itertools.product('xyz', repeat=n)}  # NF of every string of n generators, once each
    for s in itertools.product('xyz', repeat=n):
        v = nfs[s]; vals.add(v)
        for i in range(n - 1):
            if (s[i], s[i+1]) in W:
                for p in W:
                    t = s[:i] + p + s[i+2:]
                    moves += 1
                    if nfs[t] != v: ok = False; print('fail 2', s, t)
    for nf in normals(n):  # (3)
        s = ('y','x') * nf[0] + nf[1]
        if NF(s) != nf: ok = False; print('fail 3', nf)
    if len(vals) != 2 ** (n + 1) - 1: ok = False; print('fail 4', n, len(vals))
    if set(normals(n)) != vals: ok = False; print('fail 4b', n)
    if n >= 2:  # (5)
        for a in 'xyz':
            img = [ins(a, nf) for nf in normals(n - 1)]
            if len(set(img)) != len(img): ok = False; print('fail 5', n, a)
    print(f'n={n}: {len(vals)} normal forms, {moves} moves checked')
print('ALL GOOD' if ok else 'FAILED')
print('ALL', ok)
sys.exit(0 if ok else 1)
