"""Writes `NativeShellFold.lean` and `NativeShellWalk.lean`, run by `gen_port.py`: the shells in the kernel's form
(prelude, the law's rules as hypotheses over a bare R, the shell's closing as further hypotheses: closed ties, no rule
at every word). `gen_port.py` sets `KERNEL` to the kernel's `ternary/` folder and `eng` to the emitter `eng.py` of this folder."""
import os
import eng
from eng import comb, lean, Pf, Chain, rule_F, rule_S, rule_closed, ctx, trans, back, chain, pb_front, pb_back, hyp, theorem, refl, third

Q6 = os.path.join(KERNEL, 'Q6.lean')
TEXTS, NAMES = {}, []
eng.load_q6(Q6)
HEAD = open(os.path.join(os.path.dirname(Q6), 'Prelude3.lean')).read()
block = HEAD[HEAD.index('section\nvariable'):HEAD.index('/-! The rules, by kind')]


def W(s):
    return list(s)


def word(s):
    return lean(comb(list(s)))


# ---------------------------------------------------------------- the letters closed at n
def fold_letters(n):
    """from x^n ~ y^n (n odd, prime to 6, or 3): x ~ y"""
    cl = hyp('cl', comb('x' * n), comb('y' * n))
    if n == 3:
        A = Chain('yxxxx').do(rule_F('y', 'x')).pf                       # y.xxx.x ~ xxx.z.x
        B = ctx([], cl, ['z', 'x'])                                        # xxx.z.x ~ yyy.z.x
        C = Chain('yyyzx').step(0, rule_F('x', 'y').rev()).pf               # yyy.z.x ~ x.yyy.x
        D = ctx(['x'], back(cl), ['x'])                                     # x.yyy.x ~ x.xxx.x
        f = chain(A, B, C, D)                                               # y.xxxx ~ xxxxx
        return back(pb_back(f, 2))
    q, r = divmod(n, 6)
    c = Chain('y' * n)
    for k in range(q):
        c.step(6 * k, rule_S('y', 'x'))
    f = trans(cl, c.pf)                                                    # x^n ~ x^6q y^r
    f = pb_front(f, 3 * q)                                                 # x^r ~ y^r
    if r == 1:
        return f
    h5 = f
    b = ctx(['y'], h5, ['x'])                                               # y.x^5.x ~ y.y^5.x
    c2 = Chain('yyyyyyx').step(0, rule_S('y', 'x')).pf                       # y^6.x ~ x^7
    d = Chain('yxxxxxx').do(rule_F('y', 'x')).step(3, rule_F('z', 'x')).pf    # y.x^6 ~ x^6.y
    g = chain(back(d), b, c2)                                               # x^6.y ~ x^7
    return back(pb_front(g, 3))


def fold_double(n):
    """from x^n.w ~ y^n.w at every word (n = 4): x.x.w ~ y.y.w at every word"""
    assert n == 4
    mk = lambda Wt: Pf(comb(['x'] * 4 + [Wt]), comb(['y'] * 4 + [Wt]), f'(cl {lean(Wt)})', ['cl'])
    c = Chain(['y'] * 6 + ['W']).step(0, rule_S('y', 'x')).pf                  # y^6 W ~ x^6 W
    h = back(mk(comb(['y', 'y', 'W'])))                                     # y^4.yyW ~ x^4.yyW
    f = trans(back(h), c)                                                    # x^4 yy W ~ x^6 W
    return back(pb_front(f, 2))                                             # xx W ~ yy W


thms = []
for n in (3, 5, 7, 11, 13):
    pf = fold_letters(n)
    thms.append(theorem(f'shell_letters_fold_{n}',
                        f'a shell that closes the frame letters at {n}, `x^{n} ~ y^{n}`, ties `x` to `y`',
                        [('cl', f'R {word("x" * n)} {word("y" * n)}')], (comb('x'), comb('y')), pf))
pf = fold_double(4)
thms.append(theorem('shell_letters_fold_4',
                    'a shell that closes the frame letters at 4 in front of every word ties the doubled letters, `xx.W ~ yy.W`',
                    [('cl', f'∀ (w : Word), R {lean(comb(list("xxxx") + ["w"]))} {lean(comb(list("yyyy") + ["w"]))}')],
                    (comb(['x', 'x', 'W']), comb(['y', 'y', 'W'])), pf, binders=' (W : Word)'))


def lap_closing(n):
    """from x^n.w ~ x^6.w at every word (n = 4 or 8): a word tied to the word with a doubled letter in front"""
    mk = lambda Wt: Pf(comb(['x'] * n + [Wt]), comb(['x'] * 6 + [Wt]), f'(cl {lean(Wt)})', ['cl'])
    if n == 4:
        f = mk('W')                                   # x^4.W ~ x^6.W = x^4.xx.W
        return pb_front(f, 2)                          # W ~ xx.W
    f = mk('W')                                       # x^8.W ~ x^6.W, i.e. x^6.xx.W ~ x^6.W
    return pb_front(f, 3)                              # xx.W ~ W


def hub_turns_load(a, b):
    """the cube a^3 carries the doubled b to the doubled third letter: aaa.bb ~ cc.aaa (a closed tie of count 5)"""
    c = third(a, b)
    ch = Chain([a] * 3 + [b, b])
    ch.step(0, rule_F(c, a).rev())                    # aaa.b -> c.aaa
    ch.step(1, rule_F(c, a).rev())
    return ch.pf


for n in (4, 8):
    pf = lap_closing(n)
    lhs, rhs = (comb(['W']), comb(['x', 'x', 'W'])) if n == 4 else (comb(['x', 'x', 'W']), comb(['W']))
    thms.append(theorem(f'shell_lap_closing_{n}',
                        f'a closing by the lap at {n}, `x^{n}.w ~ x^6.w` (the closing of the shells of M), ties a word to the same word behind a doubled letter: a neutral',
                        [('cl', f'∀ (w : Word), R {lean(comb(["x"] * n + ["w"]))} {lean(comb(["x"] * 6 + ["w"]))}')],
                        (lhs, rhs), pf, binders=' (W : Word)'))
for a in 'xyz':
    for b in 'xyz':
        if a != b:
            pf = hub_turns_load(a, b)
            c = third(a, b)
            thms.append(theorem(f'hub_turns_load_{a}{b}',
                                f'the cube `{a*3}` carries the load `{b*2}` to the load `{c*2}`: the colour turns the assembly',
                                [], (comb([a] * 3 + [b, b]), comb([c, c] + [a] * 3)), pf))

src = f'''module

prelude
public import Q6

/-! "Shell" here: a relation that holds the pull law and closes a load taken `n` times, a tie premise. -/

/-!
# A shell that closes the frame's letters folds the frame

Outside the kernel. A shell of M closes a load taken `n` times, `x^n ~ y^n ~ z^n`, with the count kept. Over the pull law, at any frame, that closing ties the frame letters at each `n` written below (3,
5, 7, 11, 13), and the doubled letters when `n` is 4: the letters of Q6 are already closed at 6 (the square), and
each chain closes them at the common divisor of `n` and 6. Each theorem is one closed chain of the law's rules, with
the closing as its one premise.

* `shell_letters_fold_<n>`: the closing `x^n ~ y^n` (a closed tie) gives `x ~ y`, for `n` = 3, 5, 7, 11, 13.
* `shell_letters_fold_4`: the closing `x^4 w ~ y^4 w` in front of every word gives `xx W ~ yy W` in front of every word.
* `shell_lap_closing_<n>`: the other form, a load closed on the lap, `x^n w ~ x^6 w` in front of every word, makes a
  word and the word with a doubled letter in front one: for `n` = 4 and 8 a neutral.
* `hub_turns_load_<a><b>`: the cube `aaa` carries the doubled `b` to the doubled third letter, a closed tie of count
  5: relative to each cube, the doubled letter `aa` is kept and the other two are exchanged.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

{block}
{chr(10).join(thms)}
end

end Tristar3
'''
TEXTS['NativeShellFold.lean'] = src
NAMES += ['Tristar3.' + t.split('theorem ')[1].split()[0] for t in thms]


# ---------------------------------------------------------------- the walk xxyy closed at n
def Lw(n, a='x', b='y'):
    return [a, a, b, b] * n


def sh(n, a):
    """the shell of n's closing at the letter a: L_n.a ~ a.L_n (a closed tie)"""
    return hyp(f'sh{n}_{a}', comb(Lw(n) + [a]), comb([a] + Lw(n)))


def sh_rule(n, a):
    return rule_closed(Lw(n) + [a], [a] + Lw(n), sh(n, a), f'sh{n}_{a}')


def sh_hyps(n, letters='xyz'):
    return [(f'sh{n}_{a}', f'R {lean(comb(Lw(n) + [a]))} {lean(comb([a] + Lw(n)))}') for a in letters]


def lap_left(c, k):
    """the lap x^6 at place k moves one place left: s[k-1] x^6 -> x^6 s[k-1] (two clause steps, or none at x)"""
    a = c.s[k - 1]
    assert c.s[k:k + 6] == ['x'] * 6
    if a == 'x':
        return
    o = third('x', a)
    c.step(k - 1, rule_F(a, 'x'))          # a.xxx -> xxx.o
    c.step(k + 2, rule_F(o, 'x'))          # o.xxx -> xxx.a


from eng import third


def walk_rev(n):
    """(yyxx)^n.W ~ (xxyy)^n.W: the closing passes the doubled x, then the pull-back along it"""
    s = Lw(n) + ['x', 'x', 'W']                                   # = xx.(yyxx)^n.W
    c = Chain(s)
    c.step(0, sh_rule(n, 'x'))                                    # x.L.x.W
    c.step(1, sh_rule(n, 'x'))                                    # x.x.L.W
    return pb_front(c.pf, 1)                                      # xx.L'.W ~ xx.L.W, then the pull-back along xx


def walk_cube(n, cube):
    """the walk's image under the cube of `cube` (the hub's exchange) is tied to the walk, in front of every word"""
    c3 = [cube] * 3
    L = Lw(n)
    # one way: the cube moves right through L, turning each letter
    c1 = Chain(c3 + L + c3 + ['W'])
    i = 0
    while i < len(L):
        a = c1.s[i + 3]
        if a == cube:
            # cube.a with a = cube: the cube and the letter commute as strings (aaaa)
            c1.s = c1.s  # no step: xxx.x = x.xxx literally
            i += 1
            continue
        o = third(cube, a)
        c1.step(i, rule_F(o, cube).rev())                         # ccc.a -> o.ccc
        i += 1
    Limg = c1.s[:len(L)]
    # the other way: the closing passes each letter of the cube, from the left
    c2 = Chain(c3 + L + c3 + ['W'])
    for k in range(3):
        c2.step(2 - k, sh_rule(n, cube).rev())                    # cube.L -> L.cube at place 2-k
    f = trans(back(c1.pf), c2.pf)                                 # Limg.c3.c3.W ~ L.c3.c3.W
    assert cube == 'x'
    # the lap x^6 moves to the front through both sides
    cl = Chain(leaves(f.lhs))
    k = len(L)
    while k > 0:
        lap_left(cl, k); k -= 1
    cr = Chain(leaves(f.rhs))
    k = len(L)
    while k > 0:
        lap_left(cr, k); k -= 1
    g = chain(back(cl.pf), f, cr.pf)                              # x^6.Limg.W ~ x^6.L.W
    return pb_front(g, 3), Limg


from eng import leaves

walk_thms = []
for n in (2, 3):
    pf = walk_rev(n)
    walk_thms.append(theorem(f'walk_rev_{n}', f'the walk taken the other way, `(yyxx)^{n}`, is tied to `(xxyy)^{n}` in front of every word, in the shell of {n}',
                             sh_hyps(n, 'x'), (comb(['y', 'y', 'x', 'x'] * n + ['W']), comb(Lw(n) + ['W'])), pf, binders=' (W : Word)'))
    pf, Limg = walk_cube(n, 'x')
    walk_thms.append(theorem(f'walk_cube_x_{n}', f'the walk turned by the cube `xxx`, `(xxzz)^{n}`, is tied to `(xxyy)^{n}` in front of every word, in the shell of {n}',
                             sh_hyps(n, 'x'), (comb(Limg + ['W']), comb(Lw(n) + ['W'])), pf, binders=' (W : Word)'))


def euclid_step(n, m, a, shn, shm):
    """from the closings at n and m (n > m) at the letter a: the closing at n - m at a"""
    L_m, L_d = Lw(m), Lw(n - m)
    s = L_m + L_d + [a]                                           # = L_n.a
    f1 = shn                                                      # L_n.a ~ a.L_n
    c = Chain([a] + L_m + L_d)
    c.step(0, rule_closed([a] + L_m, L_m + [a], back(shm), 'shm\''))   # a.L_m.L_d ~ L_m.a.L_d
    f = trans(f1, c.pf)                                            # L_m.L_d.a ~ L_m.a.L_d
    return pb_front(f, 2 * m)


def gcd_chain(n, m, a):
    facts = {n: sh(n, a), m: sh(m, a)}
    while n != m:
        if n < m:
            n, m = m, n
        d = n - m
        facts[d] = euclid_step(n, m, a, facts[n], facts[m])
        n = d
    return facts[n], n


for (n, m) in ((3, 2), (6, 4), (13, 11)):
    pf, d = gcd_chain(n, m, 'x')
    walk_thms.append(theorem(f'join_{n}_{m}', f'one relation holding the shells of {n} and {m} holds the shell of {d} at `x`: two shells in one tie close at the common divisor',
                             sh_hyps(n, 'x') + sh_hyps(m, 'x'), (comb(Lw(d) + ['x']), comb(['x'] + Lw(d))), pf))


def multiple(n, k, a):
    """the closing at n gives the closing at k.n: the letter passes the k blocks one by one"""
    c = Chain([a] + Lw(n) * k)
    for j in range(k):
        c.step(4 * n * j, rule_closed([a] + Lw(n), Lw(n) + [a], back(sh(n, a)), f'sh{n}_{a}\''))
    return back(c.pf)


for (n, k) in ((2, 3), (3, 2), (3, 5), (5, 3)):
    pf = multiple(n, k, 'x')
    walk_thms.append(theorem(f'multiple_{n}_{k}', f'the shell of {n} holds the closing at {n * k}: the shells of {n} and {k} both hold the closing at their product',
                             sh_hyps(n, 'x'), (comb(Lw(n * k) + ['x']), comb(['x'] + Lw(n * k))), pf))

src = f'''module

prelude
public import Q6

/-! "Shell of `n`" here: a relation that holds the law and closes the walk `xxyy` taken `n` times: tie premises. -/

/-!
# The shell of n: the walk `xxyy` closed at n, its six turns, and two shells

Outside the kernel. The shell of `n` is any relation `R` that holds the law and the closing: the walk
`xxyy` (one doubled letter, then another), taken `n` times, passes each frame letter, `(xxyy)^n.a ~ a.(xxyy)^n`
(`sh<n>_<a>`, three closed ties, premises of the theorems that use them). That the walk turns the colour back (its holonomy
is trivial) and that the two sides of each closing have the same count of letters are computed, not stated here.

* `walk_rev_<n>`, `walk_cube_x_<n>`: the walk taken the other way, and the walk turned by the cube `xxx`, are tied to
  the walk in front of every word: the closing names the walk's turns, not one representative.
* `join_<n>_<m>`: a relation that holds the shells of `n` and `m` holds the shell of their common divisor, by
  Euclid's subtraction, each step one closing, the other read back, and the pull-back along the doubled letters.
* `multiple_<n>_<k>`: the shell of `n` holds the closing at `k.n`, so the shells of `n` and `m` both hold the closing
  at `n.m`.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

{block}
{chr(10).join(walk_thms)}
end

end Tristar3
'''
TEXTS['NativeShellWalk.lean'] = src
NAMES += ['Tristar3.' + t.split('theorem ')[1].split()[0] for t in walk_thms]
