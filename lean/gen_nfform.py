"""Writes steps/NF3FormSteps.lean in the plain writing: the normal form at every count, with its two case analyses
`base4_all` (a pair in front of a chain of three or more legs) and `base3_all` (a pair in front of one leg) read off
the free model.

    python3 -I lean/gen_nfform.py            the check, then lean/steps/NF3FormSteps.lean written
    python3 -I lean/gen_nfform.py --check    the check alone

The file is `nfform_head.in`, the two generated theorems, and `nfform_tail.in`. In each case of a pair `[a b ...]` in
front of a chain: either the word is itself a chain (both pairs `ab` and `bc` read by no clause, `Ok`), or one of the
lemmas `base4_*`, `base3_*` of `NF3` ties it to a normal form, `k` steps of the centre `[y x ...]` and then a chain;
the generator checks which, and that the chain's last pair is the one the hypothesis `g` covers."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plainlib as P
import gen_nf3

OK = ('xx', 'xy', 'yy', 'yz', 'zz', 'zx')
LEGS = 'xyz'
HERE = os.path.dirname(os.path.abspath(__file__))


def ok(a, b):
    return a + b in OK


def deltas(r):
    """the steps of the centre in front of a normal form, and what follows them"""
    k = 0
    while isinstance(r, tuple) and r[0] == 'y' and r[1] == 'x':
        k, r = k + 1, r[2]
    return k, r


def wrap(k, t):
    for _ in range(k):
        t = f'nf_delta ({t})'
    return t


def case4(table, a, b, c, d):
    word = (a, b, (c, d, 'W'))
    w = P.lean(word)
    if ok(a, b) and ok(b, c):
        return (f'(fun _ k => k {w} (nf_chain (chain_step (chain_step hW ok_{c}{d} g) ok_{a}{b} ok_{b}{c})) '
                f'(trefl {w}))')
    name = f'base4_{a}{b}{c}{d}'
    args, l, r = table[name]
    assert l == word, (name, l, word)
    k, rest = deltas(r)
    assert k >= 1, name
    if rest == 'W':
        nf = wrap(k, 'nf_chain hW')
    else:
        c2, d2, tail = rest
        assert tail == 'W' and d2 == d and ok(c2, d2), (name, r)
        nf = wrap(k, f'nf_chain (chain_step hW ok_{c2}{d2} g)')
    return f'(fun _ k => k {P.lean(r)} ({nf}) ({name} W))'


def case3(table, a, b, l):
    word = (a, b, l)
    w = P.lean(word)
    if ok(a, b) and ok(b, l):
        return f'(fun _ k => k {w} (nf_chain (chain_step (chain_leg leg_{l}) ok_{a}{b} ok_{b}{l})) (trefl {w}))'
    name = f'base3_{a}{b}{l}'
    args, lt, r = table[name]
    assert lt == word, (name, lt, word)
    k, rest = deltas(r)
    assert k >= 1 and rest in LEGS, (name, r)
    return f'(fun _ k => k {P.lean(r)} ({wrap(k, f"nf_chain (chain_leg leg_{rest})")}) {name})'


def base4_all(table):
    s = ('/-- a pair in front of a chain of three or more legs reaches a normal form -/\n'
         'theorem base4_all {W e c d : Word} (hW : Chain x y z W e) (f : Ok x y z c d) (g : Ok x y z d e) :\n'
         '    ∀ (a b : Word), Leg x y z a → Leg x y z b → Reach x y z (Word.tri a b (Word.tri c d W)) :=\n'
         '  f (fun c d => Ok x y z d e → ∀ (a b : Word), Leg x y z a → Leg x y z b → '
         'Reach x y z (Word.tri a b (Word.tri c d W)))\n')
    for cd in OK:
        c, d = cd
        inner = f'(Word.tri {c} {d} W)'
        s += f'    (fun g _ b ha hb => ha (fun a => ∀ (b : Word), Leg x y z b → Reach x y z (Word.tri a b {inner}))\n'
        for a in LEGS:
            s += f'        (fun _ hb => hb (fun b => Reach x y z (Word.tri {a} b {inner}))\n'
            s += ''.join(f'          {case4(table, a, b, c, d)}\n' for b in LEGS)
            s = s[:-1] + ')\n'
        s += '      b hb)\n'
    return s + '    g\n'


def base3_all(table):
    s = ('/-- a pair in front of one leg reaches a normal form -/\n'
         'theorem base3_all {l : Word} (hl : Leg x y z l) :\n'
         '    ∀ (a b : Word), Leg x y z a → Leg x y z b → Reach x y z (Word.tri a b l) :=\n'
         '  hl (fun l => ∀ (a b : Word), Leg x y z a → Leg x y z b → Reach x y z (Word.tri a b l))\n')
    for l in LEGS:
        s += f'    (fun _ b ha hb => ha (fun a => ∀ (b : Word), Leg x y z b → Reach x y z (Word.tri a b {l}))\n'
        for a in LEGS:
            s += f'        (fun _ hb => hb (fun b => Reach x y z (Word.tri {a} b {l}))\n'
            s += ''.join(f'          {case3(table, a, b, l)}\n' for b in LEGS)
            s = s[:-1] + ')\n'
        s += '      b hb)\n'
    return s


def main():
    table = gen_nf3.gen()
    used = set()
    for c, d in OK:
        for a in LEGS:
            for b in LEGS:
                if not (ok(a, b) and ok(b, c)):
                    used.add(f'base4_{a}{b}{c}{d}')
    for l in LEGS:
        for a in LEGS:
            for b in LEGS:
                if not (ok(a, b) and ok(b, l)):
                    used.add(f'base3_{a}{b}{l}')
    have = {k for k in table if k.startswith('base')}
    assert used == have, (sorted(used - have), sorted(have - used))
    body = base4_all(table) + '\n' + base3_all(table) + '\n'
    print(f'ALL PASS: {len(used)} cases need a lemma of NF3, each lemma used, every normal form checked')
    if '--check' in sys.argv[1:]:
        return
    text = open(os.path.join(HERE, 'nfform_head.in')).read() + body + open(os.path.join(HERE, 'nfform_tail.in')).read()
    open(os.path.join(HERE, 'steps', 'NF3FormSteps.lean'), 'w').write(text)
    print('wrote NF3FormSteps')


if __name__ == '__main__':
    main()
