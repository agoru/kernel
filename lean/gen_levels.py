"""Writes ternary/Levels3.lean: the turns, the rotation of the frame, and the level map at the three transpositions.

    python3 -I lean/gen_levels.py            the check, then lean/ternary/Levels3.lean written
    python3 -I lean/gen_levels.py --check    the check alone

Each tie between two rows is checked first in the free model, then proved by the nesting tie and a shortest chain of
moves of M (`plainlib.py`)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plainlib as P

FRAMES = {   # the transposition: the centre written at the frame, and the legs (E x, E y, E z) = s(a) d d
    'xy': ('yx', ('y', 'x', 'z')),
    'xz': ('zy', ('z', 'y', 'x')),
    'yz': ('xz', ('x', 'z', 'y')),
}


def rc(s):
    return P.comb(list(s))


def tie(name, doc, l, r, args=''):
    assert P.tied(l, r), (name, l, r)
    a = f' {args}' if args else ''
    return (f'{P.wrapdoc(doc)}\ntheorem {name}{a} :\n    TTie x y z {P.lean(l)}\n      {P.lean(r)} :=\n'
            f'  {P.proof(l, r, P.Names())}\n')


def main():
    out, names = [], []
    out.append('/-! ## The centre turns the legs -/\n\nsection\nvariable {x y z : Word}\n\n')
    for n, d, l, r in (('pturn_y', '`yxy ~ xyx`: the centre `yx` turns `y` into `x`', 'yxy', 'xyx'),
                       ('pturn_x', '`yxx ~ zyx`: the centre `yx` turns `x` into `z`', 'yxx', 'zyx'),
                       ('pturn_z', '`yxz ~ yyx`: the centre `yx` turns `z` into `y`', 'yxz', 'yyx')):
        out.append(tie(n, d, rc(l), rc(r)) + '\n'); names.append(n)
    out.append('''/-- the tie is kept by the rotation of the frame: the tie at `(y, z, x)` is inside the tie at `(x, y, z)` -/
theorem prot {u v : Word} (h : TTie y z x u v) : TTie x y z u v :=
  h (TTie x y z) trefl tmeet tcong tN12 tN23
    (fun w => tback (ttrans (tF1 w) (tF2 w))) (fun w => tF1 w) (fun w => tback (ttrans (tB1 w) (tB2 w)))
    (fun w => tB1 w)

end
''')
    names.append('prot')
    for nm, (d, (sx, sy, sz)) in FRAMES.items():
        X, Y, Z = rc(sx + d + d), rc(sy + d + d), rc(sz + d + d)
        fr = f'({sx + d + d}, {sy + d + d}, {sz + d + d})'
        out.append(f'\n/-! ## The level at the transposition `{nm}`: the frame `{fr}` -/\n\nsection\nvariable {{x y z : Word}}\n\n')
        for cl, (l, r), doc in (('f1', ((Y, X, 'w'), (X, Z, 'w')), 'the first front clause'),
                                ('f2', ((X, Z, 'w'), (Z, Y, 'w')), 'the second front clause'),
                                ('b1', (('w', Y, X), ('w', X, Z)), 'the first back clause'),
                                ('b2', (('w', X, Z), ('w', Z, Y)), 'the second back clause')):
            n = f'plvl_{nm}_{cl}'
            out.append(tie(n, f'{doc} of the tie at the frame `{fr}`, in the tie at `(x, y, z)`, at every word', l, r,
                           '(w : Word)') + '\n')
            names.append(n)
        n = f'plain_rung2_{nm}'
        out.append(P.wrapdoc(f'the level map at the transposition `{nm}`: the tie at the frame `{fr}`, all four of its '
                             'clauses, is inside the tie at `(x, y, z)`')
                   + f'\ntheorem {n} {{u v : Word}}\n    (h : TTie {P.lean(X)} {P.lean(Y)} {P.lean(Z)} u v) :\n'
                   f'    TTie x y z u v :=\n  h (TTie x y z) trefl tmeet tcong tN12 tN23 plvl_{nm}_f1 plvl_{nm}_f2 '
                   f'plvl_{nm}_b1 plvl_{nm}_b2\n\nend\n')
        names.append(n)
    head = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'levels3_head.in')).read()
    text = head + ''.join(out) + '\nend Tristar3\n\n' + ''.join(f'#print axioms Tristar3.{n}\n' for n in names)
    print('ALL PASS: every tie checked in the free model before it is written')
    if '--check' in sys.argv[1:]:
        return
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ternary', 'Levels3.lean'), 'w').write(text)
    print('wrote Levels3', len(names), 'theorems')


if __name__ == '__main__':
    main()
