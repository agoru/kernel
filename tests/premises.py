"""The premises of three and five letters by classes, and one derivation of x ~ y for each class that collapses, checked
step by step (python3 -I premises.py; standard library only; the derivations in premises.txt beside it).

A pair is two words u, v of one length that the heap separates. Whether the rules derive x ~ y from u ~ v depends on
r = u v^-1 alone, up to conjugation in G0, the inverse and the map phi, a -> a^-1 on the letters: the rules derive
p ~ q from u ~ v with n uses exactly when p q^-1 is a product of n conjugates of r and r^-1 (the group reading), and phi
carries x y^-1 to a conjugate of its inverse. G0 modulo its elements of odd length is written here on t = x^3 y^3 and
c = x^2, of order three each, G0+ = <t> * <c>, and tau = x^3 inverts t and keeps c; so x = tau c^-1, y = t x t^-1,
z = t^2 x t^-2. An element of G0+ is a reduced word in t, T = t^-1, c, C = c^-1; its class under conjugation in G0 is a
cyclic word up to t <-> T.
 P1 The letters so written hold the six cube clauses, and x y^-1 is in the class of ctCt.
 P2 Three letters: 243 pairs in 12 classes. Five letters: 14,283 pairs in 385 classes, those 12 among them.
 P3 For 357 classes, the chain of premises.txt: the first word is the class; each step names two words made before it,
    a rotation of the first, one of the four forms of the second (itself, its inverse, and both with t <-> T) and a
    rotation of that, and makes the class of their product, a word in the least of its forms; the last word is t or
    ctCt. So t, or x y^-1, is a product of conjugates of r and r^-1. From t, x^3 ~ y^3, and then x ~ y.
 P4 These classes hold 13,830 of the 14,283 pairs, and all but 3 of the 243. The other 28 classes hold 453 pairs, the
    438 with a model of collapse.py and the 15 that are open, in 3 classes.
 P5 At the open pair zyzyx ~ xyxyz the premise gives [U y U] ~ [W y W], at the two words U and W of fifteen letters
    below: with r = zyzyx (xyxyz)^-1, the element (U y U)(W y W)^-1 of G0 is p r p^-1 q r q^-1 at p = yyzzxxzzyyxxxxx
    and q = yyxxzzyyzzz, two conjugates of r. Reading backwards keeps the rules, so the reverse pair gives the same at U
    and W read backwards. With U ~ W beside the premise the letters are tied: collapse.py C7, and closure.c
    (./closure six) by the rules themselves."""
import os
import sys
from collections import defaultdict
from itertools import product

SWAP = str.maketrans('tT', 'Tt')
FLIP = str.maketrans('cC', 'Cc')
ORDER = str.maketrans('tTcC', '1234')   # the order of the letters that `cls` reads
OPEN = ['xyxyz zyzyx', 'xyxzx yxyzy', 'xyzyx yxzxy']
U, W = 'xxxxxxyyzzxxzzx', 'xzzxxzzxzzxxzzz'   # P5


def red(w):
    """the reduced form of a string of t, T, c, C: two equal letters together are the inverse, two inverse ones nothing"""
    out = []
    for a in w:
        while out and out[-1].lower() == a.lower():
            b = out.pop()
            if b != a:
                a = ''
                break
            a = a.swapcase()
        if a:
            out.append(a)
    return ''.join(out)


def inv(w):
    return w[::-1].swapcase()


def cyc(w):
    w = red(w)
    while len(w) > 1 and w[0].lower() == w[-1].lower():
        w = red(w[1:] + w[0])
    return w


def cls(w):
    """the class of a word under conjugation in G0 and the inverse: the least of its rotations in the four forms"""
    w = cyc(w)
    return min((f[i:] + f[:i] for f in (w, inv(w), w.translate(SWAP), inv(w).translate(SWAP)) for i in range(len(w) or 1)),
               key=lambda f: f.translate(ORDER))


def both(w):
    """the same, up to phi too"""
    return min(cls(w), cls(w.translate(FLIP)))


def mul(a, b):
    """the product in G0 of tau^e w and tau^f v"""
    return a[0] ^ b[0], red((a[1].translate(SWAP) if b[0] else a[1]) + b[1])


def inverse(a):
    return a[0], inv(a[1]).translate(SWAP) if a[0] else inv(a[1])


X = (1, 'C')
Y = mul(mul((0, 't'), X), (0, 'T'))
Z = mul(mul((0, 'T'), X), (0, 't'))
LETTER = {'x': X, 'y': Y, 'z': Z}


def value(s):
    r = (0, '')
    for a in s:
        r = mul(r, LETTER[a])
    return r


def classes(n):
    """the pairs of n letters that the heap separates, by class; one word for each element"""
    words = {}
    for s in product('xyz', repeat=n):
        words.setdefault(value(s), ''.join(s))
    els = sorted(words.items(), key=lambda e: e[1])
    out = defaultdict(list)
    for i, (g, u) in enumerate(els):
        for h, v in els[:i]:
            r = mul(g, inverse(h))[1]
            if (r.count('t') - r.count('T')) % 3:
                out[r].append((v, u))
    byclass = defaultdict(list)
    for r, pairs in out.items():
        byclass[both(r)] += pairs
    return byclass


def chain(line):
    """does this line derive a goal from its first word?"""
    first, *steps = line.split()
    made = [first]
    for st in steps:
        i, j, p, form, q = map(int, st.split('.'))
        a, b = made[i], made[j]
        b = (b, inv(b), b.translate(SWAP), inv(b).translate(SWAP))[form]
        made.append(cls(a[p:] + a[:p] + b[q:] + b[:q]))
    return first, first == cls(first) and made[-1] in (cls('t'), cls('ctCt'))


def main():
    ok = True

    def say(text, good):
        nonlocal ok
        ok &= bool(good)
        print('PASS' if good else 'FAIL', text)

    cube = {a: value(a * 3) for a in 'xyz'}
    third = {(a, b): c for a, b, c in ('xyz', 'yzx', 'zxy', 'yxz', 'zyx', 'xzy')}
    say('P1 the clauses, and x y^-1 in the class of ctCt',
        all(mul(LETTER[b], cube[a]) == mul(cube[a], LETTER[c]) for (a, b), c in third.items())
        and cls(mul(X, inverse(Y))[1]) == cls('ctCt'))
    three, five = classes(3), classes(5)
    n3, n5 = sum(map(len, three.values())), sum(map(len, five.values()))
    say('P2 %d pairs in %d classes, %d pairs in %d classes' % (n3, len(three), n5, len(five)),
        (n3, len(three), n5, len(five)) == (243, 12, 14283, 385) and set(three) <= set(five))
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, 'premises.txt'), encoding='utf-8') as f:
        read = [chain(ln) for ln in f if ln.strip() and not ln.startswith('#')]
    done = {both(w) for w, _ in read}
    say('P3 %d chains, each to t or x y^-1' % len(read),
        all(g for _, g in read) and len(read) == len(done) == 357 and done <= set(five))
    left = {k: v for k, v in five.items() if k not in done}
    count = sum(len(v) for k, v in five.items() if k in done)
    rest = sum(map(len, left.values()))
    opened = {both(mul(value(u), inverse(value(v)))[1]) for u, v in (p.split() for p in OPEN)}
    say('P4 %d pairs, %d left in %d classes, of which %d open in %d' % (
        count, rest, len(left), sum(len(five[k]) for k in opened), len(opened)),
        (count, rest, len(left)) == (13830, 453, 28) and opened <= set(left) and len(opened) == 3
        and sum(len(five[k]) for k in opened) == 15
        and sorted(len(v) for k, v in three.items() if k not in done) == [3])
    r, (p, q) = mul(value('zyzyx'), inverse(value('xyxyz'))), map(value, ('yyzzxxzzyyxxxxx', 'yyxxzzyyzzz'))
    two = mul(mul(mul(p, r), inverse(p)), mul(mul(q, r), inverse(q)))
    say('P5 [U y U] ~ [W y W] from zyzyx ~ xyxyz, by a product of two conjugates; U and W are apart',
        len(U) == len(W) == 15 and mul(two, value(W + 'y' + W)) == value(U + 'y' + U) and value(U) != value(W))
    print('ALL', ok)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
