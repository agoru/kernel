"""Writes ternary/Tri3.lean in the plain writing: the word, the positive tie, the duality, the TriStar tie and its
theorems over three letters.

    python3 -I lean/gen_tri3.py            the check, then lean/ternary/Tri3.lean written
    python3 -I lean/gen_tri3.py --check    the check alone

Each tie between two rows is stated as the psi-image of its statement in the starred writing (given below in brackets,
the middle place then read through the exchange), checked in the free model, and proved by the nesting tie and a
shortest chain of moves of M (`plainlib.py`)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plainlib as P


def br(s):
    """`[a b [c d e]]` -> a tree"""
    toks = s.replace('[', ' [ ').replace(']', ' ] ').split()
    def go(i):
        if toks[i] == '[':
            a, i = go(i + 1); b, i = go(i); c, i = go(i)
            assert toks[i] == ']'
            return (a, b, c), i + 1
        return toks[i], i + 1
    t, i = go(0)
    assert i == len(toks)
    return t


def show(t):
    """a tree as its plain row, the letters run together and the words apart: `[y x [x P W]]` -> `yxx.P.W`"""
    out = []
    for l in P.leaves(t):
        out.append(l if len(l) == 1 and l in 'xyzABC' else f'.{l}.')
    return ''.join(out).replace('..', '.').strip('.')


# name, arguments, the starred statement (the middle place read through the exchange), the doc of the plain one
TIES = [
    ('meet_xz', '', '[x x x]', '[z z z]', 'the dual pair\'s meet: `xzx ~ zxz`'),
    ('meet_xy', '', '[x y x]', '[y z y]', 'the meet of `x` with the self-dual leg: `xyx ~ yxy`'),
    ('meet_yz', '', '[y x y]', '[z y z]', 'the meet of the self-dual leg with `z`: `yzy ~ zyz`'),
    ('tristar_xz', '', '[z y x]', '[x x x]', 'the TriStar word `zyx`, the self-dual leg between the dual legs, is tied '
                                             'to the dual pair\'s meet word `xzx`'),
    ('tristar_zz', '', '[z y x]', '[z z z]', 'and to `zxz`'),
    ('turn_x', '(P W : Word)', '[y z [x P W]]', '[z x [y P W]]', 'the centre turns `x` to `z`: `yx.x ~ z.zy`, in every '
                                                                 'context'),
    ('turn_z', '(P W : Word)', '[y z [z P W]]', '[y x [y P W]]', 'the centre turns `z` to `y`: `yx.z ~ y.zy`, in every '
                                                                 'context'),
    ('turn_y', '(P W : Word)', '[y z [y P W]]', '[x x [y P W]]', 'the centre turns `y` to `x`: `yx.y ~ x.zy`, in every '
                                                                 'context'),
    ('lap_xz_comb', '(W : Word)', '[x x [x z [z z W]]]', '[y z [y z [y z W]]]', 'the square of the dual pair\'s meet '
                                                                               'is three steps of the centre, as combs: `xzxxzx ~ yxyxyx`'),
    ('lap_xy_comb', '(W : Word)', '[x y [x z [y z W]]]', '[y z [y z [y z W]]]', 'the square of `x`\'s meet with the '
                                                                               'self-dual leg is three steps of the centre, as combs: `xyxxyx ~ yxyxyx`'),
    ('lap_yz_comb', '(W : Word)', '[y x [y y [z y W]]]', '[y z [y z [y z W]]]', 'the square of the self-dual leg\'s '
                                                                               'meet with `z` is three steps of the centre, as combs: `yzyyzy ~ yxyxyx`'),
    ('lap_central_x', '(P W : Word)', '[y z [y z [y z [x P W]]]]', '[x z [z z [z z [z P W]]]]',
     'the lap commutes with `x`, the lap written `yxyxyx` on the left and `xzxzxz` on the right'),
    ('lap_central_y', '(P W : Word)', '[y z [y z [y z [y P W]]]]', '[y z [z z [z z [z P W]]]]',
     'the lap commutes with `y`'),
    ('lap_central_z', '(P W : Word)', '[y z [y z [y z [z P W]]]]', '[z z [z z [z z [z P W]]]]',
     'the lap commutes with `z`'),
    ('lap_xz', '(W : Word)', '[[x x x] [z z z] W]', '[y z [y z [y z W]]]',
     'the square of the dual pair\'s meet word, `[[x z x] [x z x] W]`, is three steps of the centre'),
    ('lap_xy', '(W : Word)', '[[x y x] [z y z] W]', '[y z [y z [y z W]]]',
     'the square of `x`\'s meet with the self-dual leg, `[[x y x] [x y x] W]`, is three steps of the centre'),
    ('lap_yz', '(W : Word)', '[[y x y] [y z y] W]', '[y z [y z [y z W]]]',
     'the square of the self-dual leg\'s meet with `z`, `[[y z y] [y z y] W]`, is three steps of the centre'),
    ('one_lap', '(W : Word)', '[[x x x] [z z z] W]', '[[x y x] [z y z] W]', 'the three squares are one lap'),
    ('meet_turn_xz', '', '[x x x]', '[y z x]', 'the dual pair\'s meet word is the centre\'s turn of `x`: '
                                               '`xzx ~ yxx` (`δ x`)'),
    ("meet_turn_xz'", '', '[x x x]', '[z x y]', 'and `xzx ~ zzy` (`z δ`)'),
    ('meet_turn_xy', '', '[x y x]', '[x x y]', '`x`\'s meet with the self-dual leg is the centre\'s turn of `y`: '
                                               '`xyx ~ xzy` (`x δ`)'),
    ('meet_turn_yz', '', '[y x y]', '[y z z]', 'the self-dual leg\'s meet with `z` is the centre\'s turn of `z`: '
                                               '`yzy ~ yxz` (`y δ`)'),
    ('count3_zyy', '', '[z y y]', '[x x y]', '`zyy ~ xzy`'),
    ('count3_xxz', '', '[x z z]', '[x x y]', '`xxz ~ xzy`'),
    ('count3_xzz', '', '[x x z]', '[z y z]', '`xzz ~ zyz`'),
    ('count3_yyx', '', '[y y x]', '[y z z]', '`yyx ~ yxz`'),
]
ABC = [
    ('ABC_meet', '', '[A A A]', '[B B B]', 'the frame of the prelude\'s letters: `A`, `B` dual, `C` self-dual; the '
                                           'dual pair\'s meet `ABA ~ BAB`'),
    ('ABC_tristar', '', '[B C A]', '[A A A]', 'the TriStar word `BCA` is tied to `ABA`'),
    ('ABC_lap', '(W : Word)', '[[A A A] [B B B] W]', '[C B [C B [C B W]]]', 'the square of `ABA` is the lap `CACACA`'),
]


def theorems(table, frame):
    out, names = [], []
    for name, args, old_l, old_r, doc in table:
        l, r = P.psi(br(old_l)), P.psi(br(old_r))
        assert P.tied(l, r), (name, l, r)
        pf = P.proof(l, r, P.Names())
        a = f' {args}' if args else ''
        out.append(f'{P.wrapdoc(doc)}\ntheorem {name}{a} :\n    TTie {frame} {P.lean(l)}\n      {P.lean(r)} :=\n  {pf}\n')
        names.append(name)
    return out, names


HEAD = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tri3_head.in')).read()


def main():
    body, names = theorems(TIES, 'x y z')
    abc, anames = theorems(ABC, 'Word.A Word.C Word.B')
    rules = ['erefl', 'emeet', 'eback', 'etrans', 'econg', 'eN12', 'eN23', 'elift', 'TDual.xz', 'TDual.zx', 'TDual.yy',
             'TDual.tri', 'tdual_symm', 'trefl', 'tmeet', 'tback', 'ttrans', 'tcong', 'tN12', 'tN23', 'tlift', 'etie',
             'tpush', 'tbpair']
    clauses = ['tF1', 'tF2', 'tB1', 'tB2'] + [f'{s}_{p}_{q}' for s in ('tF', 'tB') for p in P.PAIRS for q in P.PAIRS if p != q]
    duals = ['front_dual_yx', 'front_dual_xz', 'front_dual_zy', 'tristar_sd', 'meet_xz_sd', 'meet_xy_dual',
             "meet_xy_dual'"]
    text = HEAD.replace('-- THE TIES --\n', '\n'.join(body)).replace('-- THE LETTERS --\n', '\n'.join(abc))
    allnames = rules + clauses + names[:5] + duals + names[5:] + ['both_orientations'] + anames
    text += ''.join(f'#print axioms Tristar3.{n}\n' for n in allnames)
    print('ALL PASS: every psi-image tied in the free model')
    if '--check' in sys.argv[1:]:
        return
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ternary', 'Tri3.lean'), 'w').write(text)
    print('wrote Tri3', len(allnames), 'theorems')


if __name__ == '__main__':
    main()
