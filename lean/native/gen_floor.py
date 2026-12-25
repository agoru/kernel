#!/usr/bin/env python3
"""Writes `NativeFloor.lean`, `NativeOneThree.lean` and `AxiomsFloor.lean`. `NativeFloor`: thirteen of the law's own
rules carry the law's twenty-one (the rules of `R` in `ternary/Prelude3`, no copy). `NativeOneThree`: the law as the
congruence and one triplet, the frames of the turn read both ways written out, at seven of its nine roles (`Seven`) or at three
frames of the map in a row (`Row3_x`, `Row3_z`), or as the centre and the load triplet written in front at three
frames (`Nine`), carries the twenty-one, and the twenty-one carry each instance of the triplet at the map's six frames
(`Instances`). On `R` alone, three frames of the map in a row with the centre give the fourth and the centre one step
on, and six steps return (`Step6`, `Nine` at the six namings of the letters).

The thirteen are a subset of the twenty-one, each rule as the law writes it: the meet and the congruence (the
relation's own rules), the six nestings at the letters, the three cube clauses `z.xxx`, `x.yyy`, `x.zzz` in front of
every word, the pull-back in front along `xx` (undo) and behind along `yy` (odnu). The section `E13` states the eight
others as theorems, so the thirteen carry the twenty-one; the converse is one application per rule, each being a rule
of the law. Read as relations of the letters (each clause a tie of closed words), the thirteen are kept by the law's
exchange. That no twelve of the law's rules carry it is read in models; which thirteen do is read by a bounded closure
(`floor.py`, outside the kernel).

The chains reuse `gencarry.py` (its words, its bounded closure on strings and its writer), read as source by its
path, as `gencarry.py` reads `emit.py`. A chain is found by the closure; the closure is no step of a proof, and Lean
checks each term.

    python3 -I gen_floor.py           write the files
    python3 -I gen_floor.py --check   compare the files with what would be written
"""
import os
import re
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
_OV = os.path.join(HERE, 'oversort.py'); OV = {}
exec(compile(open(_OV, encoding='utf-8').read(), _OV, 'exec'), OV)
_GC = os.path.join(HERE, 'gencarry.py')
gc = types.ModuleType('gencarry')
gc.__file__ = _GC
sys.modules['gencarry'] = gc
exec(compile(open(_GC, encoding='utf-8').read(), _GC, 'exec'), gc.__dict__)

LAW = gc.LAWQ6
NEST = gc.NEST
# the thirteen: each rule of the law as the law writes it
KEPT_CLAUSES = ['tie_F_zxxx', 'tie_F_xyyy', 'tie_F_xzzz']
E13 = ['tie_meet', 'tie_cong'] + NEST + KEPT_CLAUSES + ['tie_pbF_x', 'tie_pbB_y']
REST = ['tie_refl', 'tie_F_yxxx', 'tie_F_zyyy', 'tie_F_yzzz', 'tie_pbF_y', 'tie_pbF_z', 'tie_pbB_x', 'tie_pbB_z']
FILES = {}


def e13():
    sec = gc.Section('E13', gc.law_hyps(LAW, E13),
        "Assumed: thirteen rules of the law, each as the law writes it. The relation's own rules: the meet and the\n"
        "congruence. The +1, the form: the nesting at the three letters, both halves. Self: the cube clauses\n"
        "`z.xxx.w ~ xxx.y.w`, `x.yyy.w ~ yyy.z.w` and `x.zzz.w ~ zzz.y.w` in front of every word. Undo: the pull-back in\n"
        "front along `xx`. Odnu: the pull-back behind along `yy`. Recovered, as the law writes them, the eight others:\n"
        "reflexivity, the clauses `y.xxx`, `z.yyy`, `y.zzz`, and the pull-backs in front along `yy`, `zz` and behind\n"
        "along `xx`, `zz`.")
    gc.refl_from_meet(sec, LAW)
    ctx = gc.Ctx(centres='xyz', refl=sec.call('tie_refl'))
    front = {}
    for name in KEPT_CLAUSES:
        s, t = gc.law_sides(LAW, name)
        front[(tuple(s), tuple(t))] = name
    clo = gc.Closure('xyz', 9, [], list(front), ['x'], ['y'])
    d = gc.Deriv(clo, ctx, sec, [], front)
    gc.clauses_from_closed(sec, ctx, d, LAW, [c for c in gc.CLAUSES if c not in KEPT_CLAUSES])
    gc.pulls_from_squares(sec, ctx, d, LAW)
    assert sorted(n for _, n, *_ in gc.LAWTHMS) == sorted(REST), [n for _, n, *_ in gc.LAWTHMS]
    return sec


# ================================================================ 1 + 3 over the turn
NEXT = {'x': 'y', 'y': 'z', 'z': 'x'}
FRONT2 = [('tie_F_zxxx', 'x'), ('tie_F_xyyy', 'y'), ('tie_F_yzzz', 'z')]     # the clause in front at each frame
REST2 = ['tie_F_yxxx', 'tie_F_zyyy', 'tie_F_xzzz']


class Clo2(gc.Closure):
    """The bounded closure of `gencarry.py` with rules behind as well: a block preceded by at least one letter."""
    def __init__(self, letters, N, front, back, cf, cb):
        self.letters, self.N, self.cf, self.cb = letters, N, cf, cb
        self.front = [(tuple(s), tuple(t)) for s, t in front]
        self.back = [(tuple(s), tuple(t)) for s, t in back]
        self.facts, self.parent, self.adj = [], {}, {}
        for n in range(1, N + 1, 2):
            for s in gc.product(letters, repeat=n):
                self.parent[s] = s
                self.adj[s] = []
        for kind, rules in (('front', self.front), ('back', self.back)):
            for s, t in rules:
                k = len(s)
                for m in range(k + 1, N + 1, 2):
                    for i in range(m - k):
                        j = i if kind == 'front' else i + 1
                        for pre in gc.product(letters, repeat=j):
                            for suf in gc.product(letters, repeat=m - k - j):
                                self.union(pre + s + suf, pre + t + suf, (kind, (s, t), j))
        todo = []
        while True:
            for fid in todo:
                self.propagate(fid)
            todo = self.cancel()
            if not todo:
                break


class Ctx2(gc.Ctx):
    """The steps of `gencarry.py`, the nesting at a letter being a theorem of the section"""
    def __init__(self, sec, **kw):
        super().__init__(centres='xyz', **kw)
        self.sec = sec

    def n12(self, a, b, c, d, e):
        assert gc.leaf(c) and c in self.centres
        return gc.P(gc.T(gc.T(a, b, c), d, e), gc.T(a, gc.T(b, c, d), e),
                    self.sec.call(f'tie_N12_{c}', gc.L(a), gc.L(b), gc.L(d), gc.L(e)))

    def n23(self, a, b, c, d, e):
        assert gc.leaf(c) and c in self.centres
        return gc.P(gc.T(a, gc.T(b, c, d), e), gc.T(a, b, gc.T(c, d, e)),
                    self.sec.call(f'tie_N23_{c}', gc.L(a), gc.L(b), gc.L(d), gc.L(e)))


class Deriv2(gc.Deriv):
    """The chains of `Clo2`, written in a section whose pull-backs and clauses are its own theorems."""
    def __init__(self, clo, ctx, sec, front_names, back_names):
        super().__init__(clo, ctx, sec, [], front_names)
        self.back_names = back_names

    def fact(self, fid):
        s, t, why = self.clo.facts[fid]
        if fid not in self.lemma:
            kind, c, A, B = why
            inner = self.chain(A, B)
            ctx = self.ctx
            if kind == 'pbF':
                term, how = self.sec.call(f'tie_pbF_{c}', inner.term), f"in front along the doubled `{c}`"
            else:
                q = ctx.trans(ctx.to_rc(gc.T(gc.rc(s), c, c)), inner, ctx.back(ctx.to_rc(gc.T(gc.rc(t), c, c))))
                term, how = self.sec.call(f'tie_pbB_{c}', q.term), f"behind along the doubled `{c}`"
            name = f"t_{''.join(s)}_{''.join(t)}"
            self.sec.tie(name, gc.P(gc.rc(s), gc.rc(t), term),
                         f"`{''.join(s)} ~ {''.join(t)}`: the chain `{''.join(A)} ~ {''.join(B)}`, then the pull-back {how}")
            self.lemma[fid] = name
        return gc.P(gc.rc(s), gc.rc(t), self.sec.call(self.lemma[fid]))

    def chain(self, a, b):
        ctx, ps, cur = self.ctx, [self.ctx.refl(gc.rc(a))], list(a)
        for u, v, why, rev in self.clo.path(a, b):
            assert list(u) == cur
            if why[0] == 'fact':
                p, i = self.fact(why[1]), why[2]
            elif why[0] == 'front':
                p, i = self.front(why[1], u, why[2]), why[2]
            else:
                (s, t), j = why[1], why[2]
                W = u[j - 1]
                p, i = gc.P(gc.lc([W] + list(s)), gc.lc([W] + list(t)), f"({self.back_names[(s, t)]} {gc.L(W)})"), j - 1
            if rev:
                p = ctx.back(p)
            step, cur = ctx.place(cur, i, p)
            ps.append(step)
        assert cur == list(b)
        return ctx.trans(*ps)


def rest_clauses(sec, front, back):
    """the other turn's three clauses in front, from the clauses in front and behind at the turn's frames: a closed tie
    behind `x`, then the pull-back in front along `xx`"""
    ctx = Ctx2(sec, refl=sec.call('tie_refl'), meet=sec.call('tie_meet'))
    clo = Clo2('xyz', 9, list(front), list(back), ['x'], ['y'])
    d = Deriv2(clo, ctx, sec, front, back)
    for name in REST2:
        lhs_s, rhs_s = gc.law_sides(LAW, name)
        k = d.closed(f"k_{name[4:]}", ['x'] + lhs_s, ['x'] + rhs_s, f"`x.{''.join(lhs_s)} ~ x.{''.join(rhs_s)}`")
        step, _ = ctx.place(['x', 'x'] + lhs_s + ['w'], 1, k)
        gc.law_thm(sec, LAW, name, sec.call('tie_pbF_x', step.term),
                   f"the clause `{''.join(lhs_s)}.w ~ {''.join(rhs_s)}.w` in front of every word: its closed tie behind `x`, then the pull-back in front along `xx`")


# ---------------------------------------------------------------- the triplet at roles and at frames in a row
FRONT_AT = {a: name for name, a in FRONT2}          # the clause in front at the turn's frame at each letter


def roles(ns, kF, kB, mF, mB, doc):
    """The congruence, the nesting at the three letters (both lines), and the instances of the clause and the pull-back
    with the meet named by their letters: the clause in front at the letters `kF` and behind at `kB`, the pull-back with
    the meet in front at `mF` and behind at `mB`. They carry the twenty-one: the base pull-backs are the first of `mF`
    (in front) and of `mB` (behind)."""
    hyps = [('tie_cong', LAW['tie_cong'])] + [(n, LAW[n]) for n in NEST]
    front, back = {}, {}
    for a in 'xyz':
        b, c = NEXT[a], NEXT[NEXT[a]]
        if a in kF:
            hyps.append((FRONT_AT[a], LAW[FRONT_AT[a]]))
            s, t = gc.law_sides(LAW, FRONT_AT[a])
            front[(tuple(s), tuple(t))] = FRONT_AT[a]
        if a in kB:
            hyps.append((f'tie_cB_{a}', f"∀ (w : Word), R {gc.L(gc.lc(['w', a, a, a, c]))} {gc.L(gc.lc(['w', b, a, a, a]))}"))
            back[((a, a, a, c), (b, a, a, a))] = f'tie_cB_{a}'
    for c in 'xyz':
        if c in mF:
            hyps.append((f'tie_pmF_{c}', f"∀ {{s u v : Word}}, R s {gc.L(gc.T(c, c, 'u'))} → R s {gc.L(gc.T(c, c, 'v'))} → R u v"))
        if c in mB:
            hyps.append((f'tie_pmB_{c}', f"∀ {{s u v : Word}}, R s {gc.L(gc.T('u', c, c))} → R s {gc.L(gc.T('v', c, c))} → R u v"))
    sec = gc.Section(ns, hyps, doc)
    p, q = mF[0], mB[0]
    n23p = f"(tie_N23_{p} {p} {p} {p} w)"
    gc.law_thm(sec, LAW, 'tie_refl', f"(tie_pmF_{p} (tie_pmF_{p} {n23p} {n23p}) (tie_pmF_{p} {n23p} {n23p}))",
               f"reflexivity: the nesting `[{p} [{p} {p} {p}] w] ~ [{p} {p} [{p} {p} w]]` at `{p}` read twice at the pull-back with the meet along `{p}{p}` gives `[{p} {p} w] ~ [{p} {p} w]`, and that read twice gives `w ~ w`")
    rp = sec.call('tie_refl', p)
    gc.law_thm(sec, LAW, 'tie_meet', f"(tie_pmF_{p} (tie_cong {rp} {rp} h1) (tie_cong {rp} {rp} h2))",
               f"the meet: both ties put behind `{p}{p}` by the congruence, then the pull-back with the meet along `{p}{p}`")
    for c in mF:
        gc.law_thm(sec, LAW, f'tie_pbF_{c}', f"(tie_pmF_{c} {sec.call('tie_refl', gc.L(gc.T(c, c, 'u')))} h1)",
                   f"the pull-back in front along `{c}{c}`: the pull-back with the meet at the word `[{c} {c} u]` itself")
    for c in mB:
        gc.law_thm(sec, LAW, f'tie_pbB_{c}', f"(tie_pmB_{c} {sec.call('tie_refl', gc.L(gc.T('u', c, c)))} h1)",
                   f"the pull-back behind along `{c}{c}`: the pull-back with the meet behind at `[u {c} {c}]` itself")
    ctx = gc.Ctx(centres='xyz', refl=sec.call('tie_refl'), meet=sec.call('tie_meet'))
    clo = Clo2('xyz', 9, list(front), list(back), list(mF), list(mB))
    d = Deriv2(clo, ctx, sec, front, back)
    for name in gc.CLAUSES:
        if name in dict(hyps):
            continue
        lhs_s, rhs_s = gc.law_sides(LAW, name)
        k = d.closed(f"k_{name[4:]}", [p] + lhs_s, [p] + rhs_s, f"`{p}.{''.join(lhs_s)} ~ {p}.{''.join(rhs_s)}`")
        step, _ = ctx.place([p, p] + lhs_s + ['w'], 1, k)
        gc.law_thm(sec, LAW, name, sec.call(f'tie_pbF_{p}', step.term),
                   f"the clause `{''.join(lhs_s)}.w ~ {''.join(rhs_s)}.w` in front of every word: its closed tie behind `{p}`, then the pull-back in front along `{p}{p}`")
    P, T, rc, lc = gc.P, gc.T, gc.rc, gc.lc
    thrice = lambda side, e, t: sec.call(f'tie_pb{side}_{e}', sec.call(f'tie_pb{side}_{e}', sec.call(f'tie_pb{side}_{e}', t)))
    for a in 'xyz':
        if a in mF:
            continue
        k = d.closed(f"k_sqF_{p}_{a}", [p] * 7, [p] + [a] * 6, f"`{p}.{p}^6 ~ {p}.{a}^6`")
        step, _ = ctx.place([p] * 8 + ['w'], 1, k)
        sec.tie(f"sqF_{p}_{a}", P(rc([p] * 6 + ['w']), rc([a] * 6 + ['w']), sec.call(f'tie_pbF_{p}', step.term)),
                f"the square in front of every word, `{p}^6.w ~ {a}^6.w`: `{p}.{p}^6 ~ {p}.{a}^6` behind `{p}`, then the pull-back in front along `{p}{p}`",
                "(w : Word)")
        sq = lambda w: P(rc([p] * 6 + [w]), rc([a] * 6 + [w]), sec.call(f"sqF_{p}_{a}", w))
        h = P(T(a, a, 'u'), T(a, a, 'v'), 'h1')
        pr = ctx.trans(sq('u'), ctx.push(a, a, ctx.push(a, a, h)), ctx.back(sq('v')))
        gc.law_thm(sec, LAW, f'tie_pbF_{a}', thrice('F', p, pr.term),
                   f"the pull-back in front along `{a}{a}`: `{a}{a}.u ~ {a}{a}.v` behind `{a}^4`, the square at `u` and at `v`, then the pull-back in front along `{p}{p}` three times")
    for a in 'xyz':
        if a in mB:
            continue
        k = d.closed(f"k_sqB_{q}_{a}", [q] * 7, [a] * 6 + [q], f"`{q}^6.{q} ~ {a}^6.{q}`")
        step, _ = ctx.place(['w'] + [q] * 8, 1, k)
        lw = lambda c, w: lc([w] + [c] * 6)
        r = ctx.trans(ctx.to_rc(T(lw(q, 'w'), q, q)), step, ctx.back(ctx.to_rc(T(lw(a, 'w'), q, q))))
        sec.tie(f"sqB_{q}_{a}", P(lw(q, 'w'), lw(a, 'w'), sec.call(f'tie_pbB_{q}', r.term)),
                f"the square behind every word, `w.{q}^6 ~ w.{a}^6`: `{q}^6.{q} ~ {a}^6.{q}` in front of `{q}`, then the pull-back behind along `{q}{q}`",
                "(w : Word)")
        sq = lambda w: P(lw(q, w), lw(a, w), sec.call(f"sqB_{q}_{a}", w))
        h = P(T('u', a, a), T('v', a, a), 'h1')
        pr = ctx.trans(sq('u'), ctx.cong(ctx.cong(h, ctx.refl(a), ctx.refl(a)), ctx.refl(a), ctx.refl(a)), ctx.back(sq('v')))
        gc.law_thm(sec, LAW, f'tie_pbB_{a}', thrice('B', q, pr.term),
                   f"the pull-back behind along `{a}{a}`: `u.{a}{a} ~ v.{a}{a}` in front of `{a}^4`, the square at `u` and at `v`, then the pull-back behind along `{q}{q}` three times")
    return sec


def seven():
    return roles('Seven', 'yz', 'yz', 'yz', 'yz',
        "Assumed: the congruence (+1) and seven of the triplet's nine roles, a role being a part at a letter read both\n"
        "ways (a frame of the map and the frame three steps on): the nesting at the three letters (`tie_N12_*`, `tie_N23_*`), the clause\n"
        "at `y` and at `z` (in front, `tie_F_xyyy` and `tie_F_yzzz`; read backwards behind every word, `tie_cB_y`,\n"
        "`tie_cB_z`), and the pull-back with the meet at `y` and at `z`, in front and behind. The clause and the pull-back\n"
        "at `x` are left out. Recovered, as the law writes them, the law's twelve rules that are not assumed: reflexivity,\n"
        "the meet, the four other clauses in front from closed ties behind `y`, and the six pull-backs, those at `x` from\n"
        "the squares `x^6 ~ y^6`. So they carry the twenty-one.")


def rows():
    """Three frames of the map in a row (0, 1, 2), each instance written out, with one pull-back in front left out."""
    out = []
    for keep, drop in (('x', 'z'), ('z', 'x')):
        out.append(roles(f'Row3_{keep}', 'xz', 'y', keep, 'y',
            "Assumed: the congruence (+1) and the triplet at three frames of the map in a row, each instance written out,\n"
            "with the nesting at a letter as the law's two lines: frame 0 (in front, `x y z`), the nesting at `x`, the\n"
            "clause `z.xxx.w ~ xxx.y.w`; frame 1 (behind, `y z x`), the nesting at `y`, the pull-back with the meet behind\n"
            "along `yy`, the clause `w.yyy.x ~ w.z.yyy`; frame 2 (in front, `z x y`), the nesting at `z`, the clause\n"
            f"`y.zzz.w ~ zzz.x.w`; and of the two pull-backs with the meet in front, the one along `{keep}{keep}` alone.\n"
            f"Twelve. The one along `{drop}{drop}` is left out. Recovered, as the law writes them, the law's twelve rules that\n"
            "are not assumed, the pull-back along it among them: the twelve carry the twenty-one."))
    return out


def nine(row):
    """The 9-role form: the centre (the congruence, the pull-back with the meet in front along `xx` and behind along
    `yy`) and the load triplet (the nesting at a letter, both lines, and its cube clause), every line written in front,
    at the three frames `x y z`, `y x z`, `z x y`. Through `Row3_x`: the clause of `Row3_x`'s frame 1, behind, is the
    front clause at `y` read back by the pull-back behind along `yy`."""
    hyps = [('tie_F_zyyy', LAW['tie_F_zyyy']) if n == 'tie_cB_y' else (n, h) for n, h in row.hyps]
    sec = gc.Section('Nine', hyps,
        "Assumed: the centre (+1), the congruence and the pull-back with the meet in front along `xx` and behind along\n"
        "`yy`; and the load triplet at three frames, the nesting at the frame's letter (the law's two lines) and the cube\n"
        "clause `c.aaa.w ~ aaa.b.w` at the frame `a b c`, in front of every word, at `x y z` (`z.xxx ~ xxx.y`), `y x z`\n"
        "(`z.yyy ~ yyy.x`) and "
        "`z x y` (`y.zzz ~ zzz.x`). Twelve, every one written in front. Recovered: the clause behind of `Row3_x`'s frame 1,\n"
        "`w.yyy.x ~ w.z.yyy` (`cB_y`: a doubled `y` behind both sides, the nesting at the letters, the front clause at `y`,\n"
        "the pull-back behind along `yy`), then, through `Row3_x`, as the law writes them, the law's eleven rules that\n"
        "are not assumed: the twelve carry the twenty-one. The clause read backwards is the clause with the frame's two\n"
        "dual loads exchanged, so the second frame, `y z x` read backwards in `Row3_x`, is written here in front as `y x z`.")
    args = {}
    gc.law_thm(sec, LAW, 'tie_refl', gc.cite(row, 'tie_refl', args, 'w'), "reflexivity, as in `Row3_x`")
    gc.law_thm(sec, LAW, 'tie_meet', gc.cite(row, 'tie_meet', args, 'h1', 'h2'), "the meet, as in `Row3_x`")
    gc.law_thm(sec, LAW, 'tie_pbB_y', gc.cite(row, 'tie_pbB_y', args, 'h1'), "the pull-back behind along `yy`, as in `Row3_x`")
    rf, mt = sec.call('tie_refl'), sec.call('tie_meet')
    tr = lambda a, b: f"(tie_trans {rf} {mt} {a} {b})"
    bk = lambda a: f"(tie_back {rf} {mt} {a})"
    t = gc.T
    inner = tr(tr(f"(tie_N12_y {gc.L(t('w', 'z', 'y'))} y y y)", f"(tie_N12_y w z {gc.L(t('y', 'y', 'y'))} y)"),
               tr(f"(tie_cong ({rf} w) (tie_F_zyyy y) ({rf} y))",
                  bk(tr(f"(tie_N12_x {gc.L(t('w', 'y', 'y'))} y y y)", f"(tie_N12_y w y {gc.L(t('y', 'x', 'y'))} y)"))))
    sec.add('cB_y', "(w : Word)", f"R {gc.L(gc.lc(['w', 'y', 'y', 'y', 'x']))} {gc.L(gc.lc(['w', 'z', 'y', 'y', 'y']))}",
            bk(sec.call('tie_pbB_y', inner)),
            "the clause of `Row3_x`'s frame 1, behind every word, `w.yyy.x ~ w.z.yyy`: `yy` put behind both sides of "
            "`w.z.yyy ~ w.yyy.x`, the nestings at `y` and `x`, the front clause at `y` in the middle, then the pull-back "
            "behind along `yy`")
    args = {'tie_cB_y': sec.call('cB_y')}
    for name in ['tie_F_yxxx', 'tie_F_xyyy', 'tie_F_xzzz', 'tie_pbF_x', 'tie_pbF_y', 'tie_pbF_z', 'tie_pbB_x', 'tie_pbB_z']:
        binders, _ = gc.split_rule(LAW[name])
        extra = gc.explicit_args(binders)
        term = gc.cite(row, name, args, *extra)
        gc.law_thm(sec, LAW, name, term,
                   "`Row3_x`'s theorem" + (", its clause behind at `y` given by `cB_y`" if 'cB_y' in term else ""))
    return sec


# ---------------------------------------------------------------- from frame to frame, on R alone
def frames6():
    """The six frames of the map from `(in front; x, y, z)`: the map takes `(side; a, b, c)` to `(other side; b, c,
    a)`. Each frame with its load triplet: the nesting at `a` and the clause in front of every word, `c.aaa ~ aaa.b` in
    front and `b.aaa ~ aaa.c` behind (the dual loads exchanged), named as the law names it."""
    out, fr = [], ('F', 'x', 'y', 'z')
    for _ in range(6):
        s, a, b, c = fr
        out.append((s, a, b, c, f"tie_F_{c if s == 'F' else b}{a * 3}"))
        fr = ('B' if s == 'F' else 'F', b, c, a)
    return out


def rename(name, sg):
    """a rule's name with its letters renamed by `sg`: `tie_N12_x`, `tie_F_zxxx`, `tie_pmF_x`"""
    head, _, tail = name.rpartition('_')
    return f"{head}_{''.join(sg[c] for c in tail)}" if set(tail) <= set('xyz') else name


def step6(nine_sec):
    """Block `k`: the centre (the congruence, a pull-back with the meet in front and one behind) and the load triplet at
    the frames `k`, `k+1`, `k+2` of the map. Block 0 is `Nine`'s twelve, and block `k` is `Nine` at the naming of the
    letters that carries its three clauses to those of block `k`. Block `k` gives the clause of frame `k+3`
    (`next_k`) and the pull-backs of block `k+1` that it does not hold (`centreF_k`, `centreB_k`); the nestings at the
    three letters are in every block. Block 6 is block 0. Each theorem is one theorem of `Nine` at a naming."""
    pm = lambda side, c: (f"∀ {{s u v : Word}}, R s {gc.L(gc.T(c, c, 'u'))} → R s {gc.L(gc.T(c, c, 'v'))} → R u v"
                          if side == 'F' else
                          f"∀ {{s u v : Word}}, R s {gc.L(gc.T('u', c, c))} → R s {gc.L(gc.T('v', c, c))} → R u v")
    hyps = ([('tie_cong', LAW['tie_cong'])] + [(n, LAW[n]) for n in NEST] + [(n, LAW[n]) for n in gc.CLAUSES]
            + [(f'tie_pm{s}_{c}', pm(s, c)) for s in 'FB' for c in 'xyz'])
    sec = gc.Section('Step6', hyps,
        "No relation but `R`: a frame is a side and three words `(a; b, c)`, and a frame of `R` is one at which `R`\n"
        "holds the load triplet, the nesting at `a` (the law's two lines) and the clause in front of every word,\n"
        "`c.aaa ~ aaa.b` in front and `b.aaa ~ aaa.c` behind. The map takes `(a; b, c)` on one side to `(b; c, a)` on the\n"
        "other; from `(x; y, z)` in front its frames are 0 to 5, and 6 is 0. Block `k`: the centre, the congruence and a\n"
        "pull-back with the meet in front and one behind, and the frames `k`, `k+1`, `k+2`; block 0 is `Nine`'s twelve.\n"
        "Recovered: block `k` gives the clause of frame `k+3` (`next_k`), whose nestings are those of frame `k`, and the\n"
        "pull-backs of block `k+1` that it does not hold (`centreF_k`, `centreB_k`). So three frames in a row with the\n"
        "centre give the fourth, the centre carried one step, and six steps return to block 0. Each theorem is one of\n"
        "`Nine`'s at a naming of the letters: an instance, no new chain. The variables name each block's rules among the\n"
        "law's nestings and clauses and the pull-backs with the meet at every letter; a theorem includes its block's.")
    fr = frames6()
    base = {fr[i][4]: fr[i][4] for i in range(3)}
    blocks = []
    for k in range(7):
        clauses = {fr[(k + i) % 6][4] for i in range(3)}
        sgs = [dict(zip('xyz', p)) for p in ('xyz', 'xzy', 'yxz', 'yzx', 'zxy', 'zyx')]
        sg = [g for g in sgs if {rename(n, g) for n in base} == clauses]
        assert len(sg) == 1, (k, sg)
        blocks.append(sg[0])
    assert blocks[6] == blocks[0]
    for k in range(6):
        sg, inv = blocks[k], {v: u for u, v in blocks[k].items()}
        args = {n: rename(n, sg) for n in nine_sec.names}
        hyp = dict(nine_sec.hyps)

        def cite(name, *extra):
            """`Nine`'s theorem at the naming: the letters it reads (its rules' and its statement's) named"""
            read = " ".join([LAW.get(name, '')] + [hyp[n] for n in nine_sec.used[name]])
            lets = " ".join(f"({a} := {sg[a]})" for a in 'xyz' if re.search(rf"\b{a}\b", read))
            return (f"(Nine.{name} {lets} (R := R) "
                    + " ".join([args[n] for n in nine_sec.used[name]] + list(extra)) + ")")
        nxt = fr[(k + 3) % 6]
        pre = f"frames {k}, {(k + 1) % 6}, {(k + 2) % 6}"
        bstr, astr = nxt[4][6], nxt[1]
        third = next(c for c in 'xyz' if c not in (bstr, astr))
        binders, statement = gc.split_rule(LAW[nxt[4]])
        sec.add(f'next_{k}', binders, statement, cite(rename(nxt[4], inv), 'w'),
                f"{pre}: the clause of frame {(k + 3) % 6}, `{bstr}.{astr * 3} ~ {astr * 3}.{third}`, "
                + ("`Nine`'s own" if k == 0 else "`Nine`'s at the naming " + ", ".join(f"`{a}` as `{sg[a]}`" for a in 'xyz')))
        have = {('F', sg['x']), ('B', sg['y'])}
        nb = blocks[k + 1]
        for side, c in (('F', nb['x']), ('B', nb['y'])):
            if (side, c) in have:
                continue
            word = (lambda v: gc.L(gc.T(c, c, v))) if side == 'F' else (lambda v: gc.L(gc.T(v, c, c)))
            sec.add(f'centre{side}_{k}', f"{{s u v : Word}} (h1 : R s {word('u')}) (h2 : R s {word('v')})", "R u v",
                    cite(f'tie_pb{side}_{inv[c]}', cite('tie_meet', 'h1', 'h2')),
                    f"{pre}: the pull-back with the meet {'in front' if side == 'F' else 'behind'} along `{c}{c}` of block "
                    f"{(k + 1) % 6}'s centre, `Nine`'s pull-back and meet at the same naming")
    return sec


def instances():
    """The twenty-one carry every instance of the triplet at the turn's three frames."""
    sec = gc.Section('Instances', gc.law_hyps(LAW, gc.RULES21),
        "Assumed: the law's twenty-one. Recovered: each instance of the triplet at the turn's three frames that is\n"
        "no rule of the law. The pull-back with the meet in front and behind at each letter (`pmF_c`, `pmB_c`), and the\n"
        "cube clause of each frame read backwards, behind every word (`cB_a`); the nestings and the clauses in front at\n"
        "the frames are the law's own rules; the nesting read backwards (`n12r_c`), the nesting at the frames read backwards,\n"
        "by the symmetry.")
    for c in 'xyz':
        sec.add(f'pmF_{c}', f"{{s u v : Word}} (h1 : R s {gc.L(gc.T(c, c, 'u'))}) (h2 : R s {gc.L(gc.T(c, c, 'v'))})", "R u v",
                f"(tie_pbF_{c} (tie_meet h1 h2))", f"the pull-back with the meet in front along `{c}{c}`")
        sec.add(f'pmB_{c}', f"{{s u v : Word}} (h1 : R s {gc.L(gc.T('u', c, c))}) (h2 : R s {gc.L(gc.T('v', c, c))})", "R u v",
                f"(tie_pbB_{c} (tie_meet h1 h2))", f"the pull-back with the meet behind along `{c}{c}`")
    for c in 'xyz':
        sec.add(f'n12r_{c}', "(a b d e : Word)",
                f"R {gc.L(gc.T('a', gc.T('b', c, 'd'), 'e'))} {gc.L(gc.T(gc.T('a', 'b', c), 'd', 'e'))}",
                f"(tie_back tie_refl tie_meet (tie_N12_{c} a b d e))",
                f"the nesting at `{c}` read backwards, as the map's frames read backwards write it")
    ctx = gc.Ctx(centres='xyz')
    fronts = {}
    for name in gc.CLAUSES:
        s, t = gc.law_sides(LAW, name)
        fronts[(tuple(s), tuple(t))] = name
    clo = gc.Closure('xyz', 9, [], list(fronts), ['x'], ['y'])
    d = gc.Deriv(clo, ctx, sec, [], fronts)
    for a in 'xyz':
        b, c = NEXT[a], NEXT[NEXT[a]]
        k = d.closed(f"k_cB_{a}", [a, a, a, c, 'y'], [b, a, a, a, 'y'], f"`{a * 3}{c}.y ~ {b}{a * 3}.y`")
        step, _ = ctx.place(['w', a, a, a, c, 'y', 'y'], 1, k)
        L1, L2 = gc.lc(['w', a, a, a, c]), gc.lc(['w', b, a, a, a])
        q = ctx.trans(ctx.to_rc(gc.T(L1, 'y', 'y')), step, ctx.back(ctx.to_rc(gc.T(L2, 'y', 'y'))))
        sec.add(f'cB_{a}', "(w : Word)", f"R {gc.L(L1)} {gc.L(L2)}", f"(tie_pbB_y {q.term})",
                f"the clause at the turn's frame at `{a}` read backwards, behind every word: `{a * 3}{c}.y ~ {b}{a * 3}.y` in front of `y`, then the pull-back behind along `yy`")
    return sec


def main():
    sec = e13()
    sec.file_ns = 'Tristar3.Floor'
    out = [gc.header("Thirteen of the law's own rules carry the twenty-one",
        "The kernel's law is untouched (`ternary/Prelude3`). `E13` is a block of thirteen of the law's twenty-one rules\n"
        "of `R`, each written as the law writes it, and states the other eight as its theorems, at the same frame and the\n"
        "same relation: the thirteen **carry** the twenty-one (`README.md`), and the twenty-one carry the thirteen, their\n"
        "own rules. So every theorem of the law is a theorem of the thirteen by one application.\n\n"
        "The law's 3+1, as `ternary/Prelude3` sorts it:\n\n"
        "| slot | prelude item | rules kept | rules recovered here |\n|---|---|---|---|\n"
        "| +1 | the form | `tie_N12_x`, `tie_N12_y`, `tie_N12_z`, `tie_N23_x`, `tie_N23_y`, `tie_N23_z` | |\n"
        "| SD | self | `tie_F_zxxx`, `tie_F_xyyy`, `tie_F_xzzz` | `tie_F_yxxx`, `tie_F_zyyy`, `tie_F_yzzz` |\n"
        "| D | undo | `tie_pbF_x` | `tie_pbF_y`, `tie_pbF_z` |\n"
        "| D' | odnu | `tie_pbB_y` | `tie_pbB_x`, `tie_pbB_z` |\n\n"
        "Outside the table, the relation's own rules: `tie_meet` and `tie_cong` kept, `tie_refl` recovered.\n\n"
        "The law's exchange (each rule read backwards, `x` and `y` exchanged) sends undo at `x` to odnu at `y`, the\n"
        "nestings to the nestings, and, read as relations of the letters (each clause a tie of closed words), the clauses\n"
        "`z.xxx` and `x.yyy` to each other and `x.zzz` to itself; as rules, it sends a clause in front of every word to a\n"
        "clause behind it, which is no rule of the twenty-one. In that reading it keeps these thirteen, and up to the\n"
        "naming of the frame they are the only thirteen of the law's rules that carry the twenty-one and are kept by an\n"
        "exchange (computed by `floor.py --classify`, a bounded closure). That no twelve of the law's rules carry the\n"
        "twenty-one is read in models (`floor.py`): a separation, outside the kernel.\n\n"
        "The chains between closed words are found by a bounded closure on the strings of the three letters (at most\n"
        "nine), with the three clauses in front of every letter and the two pull-backs; Lean checks each one.\n\n"
        "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.")]
    out.append("namespace Tristar3.Floor\n\n" + gc.HELPERS)
    out.append(sec.text())
    out.append("end Tristar3.Floor\n")
    FILES['NativeFloor.lean'] = "\n".join(out)
    sv, ins = seven(), instances()
    rw = rows()
    nn = nine(rw[0])
    st = step6(nn)
    for x in (sv, *rw, nn, st, ins):
        x.file_ns = 'Tristar3.OneThree'
    out = [gc.header("The law as the congruence and one triplet, carried by the turn read both ways",
        "The kernel's law is untouched (`ternary/Prelude3`). A frame is a side (in front, or the act read backwards) and\n"
        "the three letters in an order `a b c`. The triplet at a frame: the nesting at `a`, the pull-back with the meet\n"
        "along `aa`, the cube clause `c.aaa ~ aaa.b`, each read on the frame's side. One map turns the letters and changes\n"
        "the side, `a b c` to `b c a`; it has order six, two steps are the turn and three the reading backwards at the same\n"
        "letters. From `x y z` in front it reaches six frames, where the triplet is eighteen instances: nine roles (a part\n"
        "at a letter), each read on both sides. A part read backwards is the same rule on the other side, no recursion.\n"
        "Written once, with the act as a variable, the triplet is one object; a variable that is a function is\n"
        "outside the kernel's form, and so is the turn as a relation of its own: here the frames are written out.\n\n"
        "| section | rules | what |\n|---|---|---|\n"

        "| `Seven` | 15 | the congruence and seven roles, each read both ways: the clause and the pull-back at `x` left out |\n"
        "| `Row3_x`, `Row3_z` | 12 | the congruence and the instances at frames 0, 1, 2, one pull-back in front left out |\n"
        "| `Nine` | 12 | the centre (the congruence, the pull-backs in front along `xx` and behind along `yy`) and the load triplet (the nesting, the clause) in front at `x y z`, `y x z`, `z x y`: nine roles |\n"
        "| `Step6` | 19 | on `R` alone, block `k` (the centre and the frames `k`, `k+1`, `k+2` of the map) gives the fourth frame's clause and the next block's centre; six steps return |\n"
        "| `Instances` | 21 | the law: each instance of the triplet at the six frames |\n\n"
        "In the rows the nesting at a letter is the law's two lines, and of the two pull-backs in front (frames 0 and 2)\n"
        "the one along `zz` (`Row3_x`) or along `xx` (`Row3_z`) is left out, a theorem of the twelve.\n\n"
        "Each of `Seven`, the rows and `Nine` carries the law: it states as theorems, as the law writes them, the law's rules\n"
        "that it does not assume (twelve for `Seven` and for each row, eleven for `Nine`). The twenty-one state each of their\n"
        "instances at the six frames (`Instances`). So at the map's frames they are one law. The triplet written once at\n"
        "every letter the turn reads, with the turn as a relation of its own, is no section here: written out at the turn's\n"
        "three letters it is the nine roles at both sides, more than `Seven` assumes.\n\n"
        "`Step6` writes no new chain: each of its blocks is `Nine` at a naming of the letters, so on `R` alone three frames\n"
        "in a row with the centre give the clause of the fourth and the centre one step on, and six steps return to\n"
        "block 0. As in the rows, a frame is three words with its lines as hypotheses, no relation of its own.\n\n"
        "Needed, in models outside the kernel (`floor.py`): each of the ten schemas over the turn fails alone; of the subgroups\n"
        "of the frame symmetries (the letters permuted, the act read backwards), only the map's own and the whole group\n"
        "give the law from the start, so the turn of order three fails; the congruence and each of `Seven`'s seven roles\n"
        "fails alone, and so does each of a row's twelve lines and each of `Nine`'s twelve, so in `Step6` one frame does not\n"
        "give the next, nor two in a row the third (the clause of frame 1, or of frame 2, fails where the other eleven\n"
        "lines hold). These are statements of schemas and of written lines: the\n"
        "eighteen instances are more than needed (a row writes thirteen, and one of them is a theorem).\n\n"
        "Read so, the +1 here is the congruence, the rule the map keeps; the three are the parts it moves. That is another\n"
        "reading than `ternary/Prelude3`'s table (+1 the form; self, undo, odnu) and than `NativeFloor`'s: which part would\n"
        "be the self-dual one and which the two dual ones is not read, since no symmetry of the frames exchanges two parts.\n\n"
        "The chains between closed words are found by a bounded closure on the strings of the three letters (at most\n"
        "nine), with the clauses in front and behind and the pull-backs; Lean checks each one.\n\n"
        "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.")]
    out.append("namespace Tristar3.OneThree\n\n" + gc.HELPERS)
    out.append(sv.text())
    out += [x.text() for x in rw]
    out.append(nn.text())
    out.append(st.text())
    out.append(ins.text())
    out.append("end Tristar3.OneThree\n")
    FILES['NativeOneThree.lean'] = "\n".join(out)
    names = [f"{sec.file_ns}.tie_back", f"{sec.file_ns}.tie_trans"] + [f"{sec.file_ns}.{sec.ns}.{n}" for n in sec.used]
    names += [f"{sv.file_ns}.tie_back", f"{sv.file_ns}.tie_trans"]
    names += [f"{x.file_ns}.{x.ns}.{n}" for x in (sv, *rw, nn, st, ins) for n in x.used]
    FILES['AxiomsFloor.lean'] = ("module\n\nimport all NativeFloor\nimport all NativeOneThree\n"
                                 + "".join(f"#print axioms {n}\n" for n in names))
    bad = gc.gate([sec, sv, *rw, nn, st, ins])
    for f, text in FILES.items():
        path = os.path.join(HERE, f)
        text = OV['over_var'](text)
        if '--check' in sys.argv:
            if not os.path.exists(path) or open(path, encoding='utf-8').read() != text:
                print('DIFFERS', f)
                bad = 1
        else:
            open(path, 'w', encoding='utf-8').write(text)
    print(f"{len(names)} theorems in {len(FILES) - 1} files" + ('' if not bad else ' (check failed)'))
    sys.exit(bad)


if __name__ == '__main__':
    main()
