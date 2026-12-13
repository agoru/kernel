"""Writes ternary/NF3.lean in the plain writing: the legs, the written words, the pairs no clause reads, and the local
steps of the normal form (a pair passing the centre, a pair meeting a chain), with the frame of the prelude's letters.

    python3 -I lean/gen_nf3.py            the check, then lean/ternary/NF3.lean written
    python3 -I lean/gen_nf3.py --check    the check alone

Each tie between two rows is the psi-image of its starred statement (the table STARRED, the middle place then read through
the exchange), checked in the free model and proved by the nesting tie and a shortest chain of moves of M
(`plainlib.py`). Each is named by the letters of its plain row."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plainlib as P
from gen_tri3 import br

STARRED = [
    ('pass_xx', '(W : Word)', '[x x [y z W]]', '[y z [y z W]]'),
    ('pass_xy', '(W : Word)', '[x y [y z W]]', '[y z [y x W]]'),
    ('pass_xz', '(W : Word)', '[x z [y z W]]', '[y z [y y W]]'),
    ('pass_yx', '(W : Word)', '[y x [y z W]]', '[y z [z z W]]'),
    ('pass_yy', '(W : Word)', '[y y [y z W]]', '[y z [z x W]]'),
    ('pass_yz', '(W : Word)', '[y z [y z W]]', '[y z [z y W]]'),
    ('pass_zx', '(W : Word)', '[z x [y z W]]', '[y z [x z W]]'),
    ('pass_zy', '(W : Word)', '[z y [y z W]]', '[y z [x x W]]'),
    ('pass_zz', '(W : Word)', '[z z [y z W]]', '[y z [x y W]]'),
    ('base4_xxxz', '(W : Word)', '[x x [x z W]]', '[y z [x z W]]'),
    ('base4_xxxy', '(W : Word)', '[x x [x y W]]', '[y z [x y W]]'),
    ('base4_xxyy', '(W : Word)', '[x x [y y W]]', '[y z [y y W]]'),
    ('base4_xxyx', '(W : Word)', '[x x [y x W]]', '[y z [y x W]]'),
    ('base4_xxzx', '(W : Word)', '[x x [z x W]]', '[y z [z x W]]'),
    ('base4_xxzz', '(W : Word)', '[x x [z z W]]', '[y z [z z W]]'),
    ('base4_xyxz', '(W : Word)', '[x y [x z W]]', '[y z [y z W]]'),
    ('base4_xyxy', '(W : Word)', '[x y [x y W]]', '[y z [y y W]]'),
    ('base4_xzzx', '(W : Word)', '[x z [z x W]]', '[y z [y x W]]'),
    ('base4_xzzz', '(W : Word)', '[x z [z z W]]', '[y z [y z W]]'),
    ('base4_yxyy', '(W : Word)', '[y x [y y W]]', '[y z [y z W]]'),
    ('base4_yxyx', '(W : Word)', '[y x [y x W]]', '[y z [z x W]]'),
    ('base4_yyxz', '(W : Word)', '[y y [x z W]]', '[y z [z z W]]'),
    ('base4_yyxy', '(W : Word)', '[y y [x y W]]', '[y z [y z W]]'),
    ('base4_yzxz', '(W : Word)', '[y z [x z W]]', '[y z [x z W]]'),
    ('base4_yzxy', '(W : Word)', '[y z [x y W]]', '[y z [x y W]]'),
    ('base4_yzyy', '(W : Word)', '[y z [y y W]]', '[y z [y y W]]'),
    ('base4_yzyx', '(W : Word)', '[y z [y x W]]', '[y z [y x W]]'),
    ('base4_yzzx', '(W : Word)', '[y z [z x W]]', '[y z [z x W]]'),
    ('base4_yzzz', '(W : Word)', '[y z [z z W]]', '[y z [z z W]]'),
    ('base4_zxyy', '(W : Word)', '[z x [y y W]]', '[y z [x y W]]'),
    ('base4_zxyx', '(W : Word)', '[z x [y x W]]', '[y z [y z W]]'),
    ('base4_zyxz', '(W : Word)', '[z y [x z W]]', '[y z [x z W]]'),
    ('base4_zyxy', '(W : Word)', '[z y [x y W]]', '[y z [x y W]]'),
    ('base4_zyyy', '(W : Word)', '[z y [y y W]]', '[y z [y y W]]'),
    ('base4_zyyx', '(W : Word)', '[z y [y x W]]', '[y z [y x W]]'),
    ('base4_zyzx', '(W : Word)', '[z y [z x W]]', '[y z [z x W]]'),
    ('base4_zyzz', '(W : Word)', '[z y [z z W]]', '[y z [z z W]]'),
    ('base4_zzzx', '(W : Word)', '[z z [z x W]]', '[y z [y z W]]'),
    ('base4_zzzz', '(W : Word)', '[z z [z z W]]', '[y z [x z W]]'),
    ('base3_xxx', '', '[x x x]', '[y z x]'),
    ('base3_xxy', '', '[x x y]', '[y z y]'),
    ('base3_xxz', '', '[x x z]', '[y z z]'),
    ('base3_xyx', '', '[x y x]', '[y z y]'),
    ('base3_xzz', '', '[x z z]', '[y z y]'),
    ('base3_yxy', '', '[y x y]', '[y z z]'),
    ('base3_yyx', '', '[y y x]', '[y z z]'),
    ('base3_yzx', '', '[y z x]', '[y z x]'),
    ('base3_yzy', '', '[y z y]', '[y z y]'),
    ('base3_yzz', '', '[y z z]', '[y z z]'),
    ('base3_zxy', '', '[z x y]', '[y z x]'),
    ('base3_zyx', '', '[z y x]', '[y z x]'),
    ('base3_zyy', '', '[z y y]', '[y z y]'),
    ('base3_zyz', '', '[z y z]', '[y z z]'),
    ('base3_zzz', '', '[z z z]', '[y z x]'),
]

# the frame of the prelude's letters, (x, y, z) = (A, C, B): new name, arguments, the starred statement, doc
ABC = [
    ('centre_meets_front', '(w : Word)', '[A A w]', '[C B w]', 'the centre at the front, in the prelude\'s letters: `AB.w ~ CA.w`'),
    ('centre_meets_back', '(w : Word)', '[w B B]', '[w C A]', 'the centre at the back: `w.AB ~ w.CA`'),
    ('centre_turns_A', '(P W : Word)', '[C B [A P W]]', '[B A [C P W]]', 'the centre turns `A` to `B`: `CA.A ~ B.BC`'),
    ('centre_turns_B', '(P W : Word)', '[C B [B P W]]', '[C A [C P W]]', 'the centre turns `B` to `C`: `CA.B ~ C.BC`'),
    ('centre_turns_C', '(P W : Word)', '[C B [C P W]]', '[A A [C P W]]', 'the centre turns `C` to `A`: `CA.C ~ A.BC`'),
]


def letters(t):
    return ''.join(l for l in P.leaves(t) if l in ('x', 'y', 'z'))


def gen():
    out, names, table = [], [], {}
    for name, args, ol, orr in STARRED:
        l, r = P.psi(br(ol)), P.psi(br(orr))
        assert P.tied(l, r), (name, l, r)
        pre = name.split('_')[0]
        new = pre + '_' + (letters(l)[:2] if pre == 'pass' else letters(l))
        assert new not in table, new
        table[new] = (args, l, r)
    return table


def thm(name, args, l, r, frame, doc):
    a = f' {args}' if args else ''
    return (f'{P.wrapdoc(doc)}\ntheorem {name}{a} :\n    TTie {frame} {P.lean(l)}\n      {P.lean(r)} :=\n'
            f'  {P.proof(l, r, P.Names())}\n')


def row(t):
    s = ''
    for l in P.leaves(t):
        s += l if len(l) == 1 else f'.{l}'
    return s


def main():
    table = gen()
    passes = {k: v for k, v in table.items() if k.startswith('pass_')}
    base4 = {k: v for k, v in table.items() if k.startswith('base4_')}
    base3 = {k: v for k, v in table.items() if k.startswith('base3_')}
    names = []
    body = '/-! ## A pair passes through a step of the centre (the turn on its two legs), at every tail -/\n\nsection\nvariable {x y z : Word}\n\n'
    for k, (args, l, r) in passes.items():
        body += thm(k, args, l, r, 'x y z', f'`{row(l)} ~ {row(r)}`') + '\n'
        names.append(k)
    # pass_ex: the case analysis on the two legs, read off the nine lemmas
    by = {}
    for k, (args, l, r) in passes.items():
        a, b = l[0], l[1]
        a2, b2 = r[2][0], r[2][1]
        by[(a, b)] = (a2, b2, k)
    def case(a):
        cs = []
        for b in 'xyz':
            a2, b2, k = by[(a, b)]
            cs.append(f'(fun _ k => k {a2} {b2} leg_{a2} leg_{b2} ({k} v))')
        lam = f'(fun b => Ex2 x y z (fun a\' b\' => TTie x y z (Word.tri {a} b (Word.tri y x v)) (Word.tri y x (Word.tri a\' b\' v))))'
        return f'(fun _ hb => hb {lam}\n        ' + '\n        '.join(cs) + ')'
    body += ('/-- a pair of legs in front of a step of the centre passes through it, onto two legs -/\n'
             'theorem pass_ex {a b : Word} (v : Word) (ha : Leg x y z a) (hb : Leg x y z b) :\n'
             '    Ex2 x y z (fun a\' b\' => TTie x y z (Word.tri a b (Word.tri y x v)) (Word.tri y x (Word.tri a\' b\' v))) :=\n'
             '  ha (fun a => ∀ (b : Word), Leg x y z b →\n'
             '      Ex2 x y z (fun a\' b\' => TTie x y z (Word.tri a b (Word.tri y x v)) (Word.tri y x (Word.tri a\' b\' v))))\n'
             '    ' + '\n    '.join(case(a) for a in 'xyz') + '\n    b hb\n\nend\n\n')
    names.append('pass_ex')
    body += ('/-! ## A pair meets a chain: at most two steps of the centre close (30 lemmas at a generic tail, 15 at count 3) -/'
             '\n\nsection\nvariable {x y z : Word}\n\n')
    for d in (base4, base3):
        for k, (args, l, r) in d.items():
            body += thm(k, args, l, r, 'x y z', f'`{row(l)} ~ {row(r)}`') + '\n'
            names.append(k)
    body += 'end\n\n'
    body += FRAME_HEAD
    for name, args, ol, orr, doc in ABC:
        l, r = P.psi(br(ol)), P.psi(br(orr))
        assert P.tied(l, r), (name, l, r)
        body += thm(name, args, l, r, 'Word.A Word.C Word.B', doc) + '\n'
        names.append(name)
    body += FRAME_DUAL
    names += ['mirror_AB', 'mirror_C', 'mirror_centre_front']
    head = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nf3_head.in')).read()
    base_names = ['leg_x', 'leg_y', 'leg_z'] + [f'ok_{p}' for p in ('xx', 'xy', 'yy', 'yz', 'zz', 'zx')]
    text = head + body + 'end Tristar3\n\n' + ''.join(f'#print axioms Tristar3.{n}\n' for n in base_names + names)
    print('ALL PASS: every psi-image tied in the free model;', len(base_names + names), 'theorems')
    if '--check' in sys.argv[1:]:
        return
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ternary', 'NF3.lean'), 'w').write(text)
    print('wrote NF3')


FRAME_HEAD = '''/-! ## The frame of the prelude's letters

In the frame `(x, y, z) = (A, C, B)`: `A` and `B` dual, `C` self-dual. The centre is written `CA ~ AB ~ BC`, at the
front of every word and at the back. Read plainly, a letter doubled, `AA` or `BB`, is the square of a leg and writes no
centre. -/

'''

FRAME_DUAL = '''/-- the mirror exchanges `A` and `B` -/
theorem mirror_AB : TDual Word.A Word.C Word.B Word.A Word.B := TDual.xz Word.A Word.C Word.B

/-- the mirror keeps `C` -/
theorem mirror_C : TDual Word.A Word.C Word.B Word.C Word.C := TDual.yy Word.A Word.C Word.B

/-- the mirror carries the centre `AB` at the front to the centre `AB` at the back -/
theorem mirror_centre_front {w w' : Word} (h : TDual Word.A Word.C Word.B w w') :
    TDual Word.A Word.C Word.B (Word.tri Word.A Word.B w) (Word.tri w' Word.A Word.B) := front_dual_xz h

'''

if __name__ == '__main__':
    main()
