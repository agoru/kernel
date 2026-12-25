#!/usr/bin/env python3
"""Writes `NativeCollapse.lean`, `NativeCollapseWords.lean` and `NativeCollapseContexts.lean`: separations in their
collapse form at the letters.

Each theorem takes one premise, the tie of two words, and concludes, from the cube law's own rules, a tie of two
different letters. No reading is listed, no least relation and no map on words is read: the conclusion is a tie of
the law's own relation, and no copy rule is named.

Three parts.

* Seven of the nine separations of `bridge/Path3` (`apart_*`, the hub classes), each pair in a context of one letter
  where its count is even (none at the odd pairs), and the mirrors of two of them (each word read backwards). Path3
  puts the context of `apart_P_T` and `apart_P2_TT` behind; `collapse_P_T` and `collapse_P2_TT` put the letter in
  front, so they are the mirrors of `collapse_P_T'` and `collapse_P2_T'T'`, not instances of those two, whose collapse
  forms at the letters are `collapse_P_T_x` and `collapse_P2_TT_x` (the third part). The chain: the pull-back takes the context and the common laps off, the cube
  clauses and the squares bring the two sides to two cubes, and a cube clause with the pull-back turns a tie of two
  cubes into a tie of two letters. Written with `gen.py`'s chain writer.
* The words of three letters: each pair of `nine_apart` (a word of the nine, a word of the nine') whose alternating
  sums differ, and `xyz ~ xxx`. The chains are found outside Lean, by the closure of the cube law on the strings of
  letters to the count 7 with the premise pinned (`gen_pairs.py`'s closure, which names no copy):
  every tie it joins is recorded with its reason (a clause at a place, a shorter tie in a context, the pull-back along
  a doubled letter, the premise), and Lean checks each term. Each tie a chain cites is written once for its theorem
  (`collapse_<u>_<v>_<n>`). A tie that the closure of the law alone already joins would be written once as `col_<n>`
  and shared; none of the cited ties is one.
* The separations of `bridge/Path3` with a word behind, at each written letter (`NativeCollapseContexts`): at a word
  variable each is a schema, so each is written one member at a time. The words of six
  letters and `a^9 p w ~ b^9 p w` by chains of the closure (to the counts 7 and 11), the latter one in each class
  under the relabellings, read at the others (a relabelling of the letters maps each rule of the law to a rule of
  the law, so a theorem read at relabelled letters, each rule given as its image, is one application); those of
  twelve letters by the law and the pull-back to those of six, read at the same letters or with `y` and `z`
  exchanged.

Of the 81 pairs of `nine_apart`, 27 have one alternating sum: the reading `a - b + c` onto three letters holds the
rules, the join included, and ties each of them, so they have no collapse form at the letters; of all 351 pairs of
three letters, 108 are so. Of the other 243, 240 have their collapse forms over the eleven lines
in `results/CollapseForms.lean` (`col3_*`), the 52 here among them. The last three, `xyx ~ zyz`, `yzy ~ xzx`,
`zxz ~ yxy`, have none over the eleven: a model of the rules on the eight points of the projective line over F7 ties
them and keeps the letters apart. With the join they have one (`tests/collapse.py`, C3), not written here.
Neither model is stated here (a model is no theorem of the kernel); the closure does not join the letters of those
three, which the generator checks.

    python3 -I gen_collapse.py           write the files
    python3 -I gen_collapse.py --check   compare the files with what would be written
"""
import itertools, os, re, sys, types

HERE = os.path.dirname(os.path.abspath(__file__))
_OV = os.path.join(HERE, 'oversort.py'); OV = {}
exec(compile(open(_OV, encoding='utf-8').read(), _OV, 'exec'), OV)
sys.dont_write_bytecode = True


def load(name):
    """the script `name.py` beside this one, run from its source alone, as `gen.py`'s `sibling` runs one: no bytecode is
    read or written (a pyc in `__pycache__/` is never looked at), and nothing is looked up on a path"""
    path = os.path.join(HERE, name + '.py')
    m = types.ModuleType(name); m.__file__ = path
    exec(compile(open(path, encoding='utf-8').read(), path, 'exec'), m.__dict__)
    return m


g = load('gen')
gp = load('gen_pairs')
L3 = 'xyz'


# ================================================================ part 1: the nine separations of bridge/Path3
P, T, L, S, comb, refl, back, trans, cong = g.P, g.T, g.L, g.S, g.comb, g.refl, g.back, g.trans, g.cong
env = g.lawenv()


def cancel_front(p, a):
    """[a a U] ~ [a a V] to U ~ V: the pull-back along the doubled a in front"""
    s, t = S(p.lhs), S(p.rhs)
    assert s[:2] == [a, a] and t[:2] == [a, a] and p.lhs == comb(s) and p.rhs == comb(t)
    U, V = comb(s[2:]), comb(t[2:])
    return P(U, V, f"(tie_pbF_{a} (u := {L(U)}) (v := {L(V)}) {p.term})")


def cancel_back(p, a):
    """comb(U a a) ~ comb(V a a) to U ~ V: the pull-back along the doubled a behind"""
    s, t = S(p.lhs), S(p.rhs)
    assert s[-2:] == [a, a] and t[-2:] == [a, a] and p.lhs == comb(s) and p.rhs == comb(t)
    U, V = comb(s[:-2]), comb(t[:-2])
    q = trans(env.to_comb(T(U, a, a)), p, back(env.to_comb(T(V, a, a))))
    return P(U, V, f"(tie_pbB_{a} (u := {L(U)}) (v := {L(V)}) {q.term})")


def rewrite(p, lhs_to=None, rhs_to=None):
    if lhs_to is not None: p = trans(back(g.chain(env, S(p.lhs), list(lhs_to), g.LAWRULES)), p)
    if rhs_to is not None: p = trans(p, g.chain(env, S(p.rhs), list(rhs_to), g.LAWRULES))
    return p


def endgame(p, a, b):
    """from aaa ~ bbb (a, b two letters): b ~ c, c the third letter"""
    assert S(p.lhs) == [a] * 3 and S(p.rhs) == [b] * 3
    c = g.third(a, b); r = a
    rule = next(R for R in g.LAWRULES if R.lhs == [b, a, a, a])
    q, cur = g.walk(env, [b, b, b, b, r], [(1, p, True), (0, rule, False), (0, p, False)])
    assert cur == [b, b, b, c, r]
    q = cancel_front(q, b)                                       # [b b r] ~ [b c r]
    q = cong(refl(b), q, refl(r))                                # [b [b b r] r] ~ [b [b c r] r]
    q = trans(back(env.to_comb(q.lhs)), q, env.to_comb(q.rhs))   # comb(b b b r r) ~ comb(b b c r r)
    q = cancel_front(q, b)                                       # [b r r] ~ [c r r]
    q = cancel_back(q, r)                                        # b ~ c
    assert q.lhs == b and q.rhs == c
    return q


def c_P_T(h):       # x.x^6 ~ x.xxxyyy
    return endgame(cancel_front(cancel_front(h, 'x'), 'x'), 'x', 'y')
def c_P_Tp(h):      # x^6.x ~ yyyxxx.x
    return endgame(cancel_back(cancel_back(h, 'x'), 'x'), 'x', 'y')
def c_T_Tp(h):      # xxxyyy.x ~ yyyxxx.x
    p = rewrite(h, lhs_to='zzzxxxx')
    return endgame(cancel_back(cancel_back(p, 'x'), 'x'), 'z', 'y')
def c_nine(a, b):   # a^9 ~ b^9
    def f(h):
        p = rewrite(h, rhs_to=b * 3 + a * 6)
        for _ in range(3): p = cancel_back(p, a)
        return endgame(p, a, b)
    return f
def c_P2_TT(h):     # x.x^12 ~ x.(xxxyyy)^2
    p = cancel_front(cancel_front(h, 'x'), 'x')
    p = rewrite(p, rhs_to='zzz' + 'x' * 6)
    for _ in range(3): p = cancel_back(p, 'x')
    return endgame(p, 'x', 'z')
def c_P2_TpTp(h):   # x^12.x ~ (yyyxxx)^2.x
    p = cancel_back(cancel_back(h, 'x'), 'x')
    p = rewrite(p, rhs_to='zzz' + 'x' * 6)
    for _ in range(3): p = cancel_back(p, 'x')
    return endgame(p, 'x', 'z')
def c_TT_TpTp(h):   # (xxxyyy)^2.x ~ (yyyxxx)^2.x
    p = rewrite(h, lhs_to='zzzxxxzzzxxxx')
    p = cancel_back(cancel_back(p, 'x'), 'x')
    p = rewrite(p, lhs_to='x' * 6 + 'yyy', rhs_to='x' * 6 + 'zzz')
    for _ in range(3): p = cancel_front(p, 'x')
    return endgame(p, 'y', 'z')


TT, TpTp = 'xxxyyyxxxyyy', 'yyyxxxyyyxxx'
APART = [
    ("collapse_P_T", 'x' + 'x' * 6, 'x' + 'xxxyyy', c_P_T, "`x x^6 ~ x xxxyyy` ties `y` and `z`: the mirror of `collapse_P_T'`, each word read backwards; not an instance of `apart_P_T`, whose context is behind"),
    ("collapse_P_T'", 'x' * 6 + 'x', 'yyyxxx' + 'x', c_P_Tp, "`x^6 x ~ yyyxxx x` ties `y` and `z`: the collapse form of `apart_P_T'`"),
    ("collapse_T_T'", 'xxxyyy' + 'x', 'yyyxxx' + 'x', c_T_Tp, "`xxxyyy x ~ yyyxxx x` ties `y` and `x`: the collapse form of `apart_T_T'`"),
    ("collapse_x9_y9", 'x' * 9, 'y' * 9, c_nine('x', 'y'), "`x^9 ~ y^9` ties `y` and `z`: the collapse form of `apart_x9_y9`"),
    ("collapse_x9_z9", 'x' * 9, 'z' * 9, c_nine('x', 'z'), "`x^9 ~ z^9` ties `z` and `y`: the collapse form of `apart_x9_z9`"),
    ("collapse_y9_z9", 'y' * 9, 'z' * 9, c_nine('y', 'z'), "`y^9 ~ z^9` ties `z` and `x`: the collapse form of `apart_y9_z9`"),
    ("collapse_P2_TT", 'x' + 'x' * 12, 'x' + TT, c_P2_TT, "`x x^12 ~ x (xxxyyy)^2` ties `z` and `y`: the mirror of `collapse_P2_T'T'`, each word read backwards; not an instance of `apart_P2_TT`, whose context is behind"),
    ("collapse_P2_T'T'", 'x' * 12 + 'x', TpTp + 'x', c_P2_TpTp, "`x^12 x ~ (yyyxxx)^2 x` ties `z` and `y`: the collapse form of `apart_P2_T'T'`"),
    ("collapse_TT_T'T'", TT + 'x', TpTp + 'x', c_TT_TpTp, "`(xxxyyy)^2 x ~ (yyyxxx)^2 x` ties `z` and `x`: the collapse form of `apart_TT_T'T'`"),
]


APART_AT = {}   # name -> (the rules it includes, its two words, its two letters)


def part_apart():
    out, names = ["section apart\n" + g.LAW + "\n"], []
    for nm, a, b, f, doc in APART:
        h = P(comb(list(a)), comb(list(b)), 'h')
        q = f(h)
        term = g.lawsub(q.term)
        used = g.used_in(term, g.LAWNAMES)
        assert not any(n.startswith(('tie_tx', 'tie_ty', 'tie_tz', 'tie_f5')) for n in used), nm
        out.append(f"include {' '.join(used)} in\n/-- {doc} -/\ntheorem {nm} (h : R {L(comb(list(a)))}\n    "
                   f"{L(comb(list(b)))}) :\n    R {q.lhs} {q.rhs} :=\n  {term}\n")
        names.append(nm)
        APART_AT[nm] = (used, a, b, q.lhs, q.rhs)
    out.append("end apart\n")
    return "\n".join(out), names


# ================================================================ part 2: the words of three letters
NINE = ['xxy', 'xyx', 'xyy', 'yyz', 'yzy', 'yzz', 'zzx', 'zxz', 'zxx']
NINE_ = ['yyx', 'yxy', 'yxx', 'zzy', 'zyz', 'zyy', 'xxz', 'xzx', 'xzz']
VAL = {'x': 0, 'y': 1, 'z': 2}
def alt(w): return sum(VAL[c] * (1 if i % 2 == 0 else -1) for i, c in enumerate(w)) % 3
FOLDED = [('xyx', 'zyz'), ('yzy', 'xzx'), ('zxz', 'yxy')]   # tied in a model on eight points, letters apart
PAIRS = [(u, v) for u in NINE for v in NINE_ if alt(u) != alt(v) and (u, v) not in FOLDED] + [('xyz', 'xxx')]
assert len(PAIRS) == 52


def part_words():
    law = gp.LAWS['q6']
    sec = gp.Sec(law)
    rules = [(A, B, 'any') for (n, A, B) in law.clauses]
    fns = [gp.clause_fn(n, A, B) for (n, A, B) in law.clauses]
    base = gp.Chains(sec, gp.Closure(7, rules, len(rules)).close(), fns, 'col_', doc="the cube law: ")
    assert not base.cl.same('x', 'y')
    for (u, v) in FOLDED:
        assert not base.cl.extend([], pins=[(u, v)], targets=[('x', 'y')]).same('x', 'y')
    top, cuts = [], []
    for (u, v) in PAIRS:
        cl = base.cl.extend([], pins=[(u, v)], targets=[('x', 'y')])
        assert cl.same('x', 'y'), (u, v)
        name = f"collapse_{u}_{v}"
        lu, lv = gp.comb(u), gp.comb(v)
        what = "`xyz ~ xxx`" if (u, v) == ('xyz', 'xxx') else f"the pair `{u} ~ {v}` of `nine_apart`"
        ch = gp.Chains(sec, cl, fns, f"{name}_", pins={(u, v): gp.P(lu, lv, 'h')}, base=base,
                       prems={'h': f"R {gp.Lw(lu)} {gp.Lw(lv)}"}, doc=f"the cube law with {what}: ")
        ch.tie('x', 'y', name=name, doc=f"the cube law with {what} ties `x` and `y`")
        top.append(name)
        cuts.append(len(sec.text))
    for n in sec.used.values():
        assert not any(r.startswith(('tie_tx', 'tie_ty', 'tie_tz', 'tie_f5')) for r in n)
    return sec, cuts, list(gp.NAMES), top



# ================================================================ parts 3 and 4: the relabellings, the other pairs
PERMS = [dict(zip(L3, p)) for p in itertools.permutations(L3)]      # the six relabellings, the identity first
def img(s, w): return ''.join(s[c] for c in w)
def rule_at(s, n):
    """the rule `n` of the cube law read at the relabelled letters `s`: again a rule of the law, by its name"""
    m = re.fullmatch(r"tie_(N12|N23|pbF|pbB)_([xyz])", n)
    if m: return f"tie_{m.group(1)}_{s[m.group(2)]}"
    m = re.fullmatch(r"tie_F_([xyz])([xyz]{3})", n)
    if m: return f"tie_F_{s[m.group(1)]}{img(s, m.group(2))}"
    assert n in ('tie_refl', 'tie_meet', 'tie_cong'), n
    return n
def letters_of(names, words):
    """the letters a theorem's statement names: those of its words and of the rules it includes"""
    out = set(''.join(words))
    for n in names:
        m = re.fullmatch(r"tie_(?:N12|N23|pbF|pbB)_([xyz])", n)
        if m: out.add(m.group(1))
        m = re.fullmatch(r"tie_F_([xyz])([xyz])[xyz]{2}", n)
        if m: out |= {m.group(1), m.group(2), g.third(m.group(1), m.group(2))}
    return out
def read_at(src, used, s, words, arg):
    """the theorem `src`, whose included rules are `used` and whose statement names `words`, read at the relabelled
    letters `s` by one application: each letter named, each rule given as its image, `arg` its premise"""
    named = ' '.join(f"({c} := {s[c]})" for c in L3 if c in letters_of(used, words))
    return f"({src} {named} {' '.join(rule_at(s, n) for n in used)} {arg})"


def part_contexts():
    """the separations of `bridge/Path3` read with a word behind, at each written letter W (and P): `x^6 W ~ xxxyyy W`,
    `x^6 W ~ yyyxxx W`, `xxxyyy W ~ yyyxxx W` by chains of the closure to the count 7; `a^9 P W ~ b^9 P W` by chains of
    the closure to the count 11, one in each class under the relabellings, read at the others; and the three of twelve
    letters by the pull-back to the first three, read at relabelled letters"""
    law = gp.LAWS['q6']
    sec = gp.Sec(law)
    rules = [(A, B, 'any') for (n, A, B) in law.clauses]
    fns = [gp.clause_fn(n, A, B) for (n, A, B) in law.clauses]
    at = {}       # name -> (the rules it includes, its two words, its two letters)
    top, cuts = [], []
    def chain_thm(base, name, u, v, doc):
        cl = base.cl.extend([], pins=[(u, v)], targets=[('x', 'y')])
        assert cl.same('x', 'y'), (u, v)
        lu, lv = gp.comb(u), gp.comb(v)
        ch = gp.Chains(sec, cl, fns, f"{name}_", pins={(u, v): gp.P(lu, lv, 'h')}, base=base,
                       prems={'h': f"R {gp.Lw(lu)} {gp.Lw(lv)}"}, doc=f"the cube law with `{u} ~ {v}`: ")
        ch.tie('x', 'y', name=name, doc=doc)
        at[name] = (sec.used[name], u, v, 'x', 'y'); top.append(name); cuts.append(len(sec.text))
    def read_thm(name, src, s, u, v, arg, doc):
        used, a, b, c, d = at[src] if src in at else APART_AT[src]
        lu, lv = gp.comb(u), gp.comb(v)
        term = read_at(src, used, s, [a, b, c + d], arg)
        sec.thm(name, '', gp.P(s[c], s[d], term), doc, prems={'h': f"R {gp.Lw(lu)} {gp.Lw(lv)}"})
        at[name] = (sec.used[name], u, v, s[c], s[d]); top.append(name); cuts.append(len(sec.text))
    # the words of six letters with a letter behind
    b7 = gp.Chains(sec, gp.Closure(7, rules, len(rules)).close(), fns, 'col7_', doc="the cube law: ")
    six = [('P_T', 'x' * 6, 'xxxyyy'), ("P_T'", 'x' * 6, 'yyyxxx'), ("T_T'", 'xxxyyy', 'yyyxxx')]
    for (nm, A, B) in six:
        for w in L3:
            if nm != 'P_T' and w == 'x': continue          # collapse_P_T', collapse_T_T'
            chain_thm(b7, f"collapse_{nm}_{w}", A + w, B + w,
                      f"`{A} {w} ~ {B} {w}` ties `x` and `y`: a chain of the closure to the count 7")
    # a^9 P W ~ b^9 P W
    b11 = gp.Chains(sec, gp.Closure(11, rules, len(rules)).close(), fns, 'col11_', doc="the cube law: ")
    key = lambda a, b, p, w: (min(a, b), max(a, b), p, w)
    nine = [(a, b, p, w) for (a, b) in (('x', 'y'), ('x', 'z'), ('y', 'z')) for p in L3 for w in L3]
    done = set()
    for k in nine:
        if k in done: continue
        a, b, p, w = k
        src = f"collapse_{a}9_{b}9_{p}{w}"
        chain_thm(b11, src, a * 9 + p + w, b * 9 + p + w, f"`{a}^9 {p} {w} ~ {b}^9 {p} {w}` ties `x` and `y`: a chain of "
                  f"the closure to the count 11")
        done.add(k)
        for s in PERMS[1:]:
            m = key(s[a], s[b], s[p], s[w])
            if m in done: continue
            a2, b2, p2, w2 = m
            u, v = a2 * 9 + p2 + w2, b2 * 9 + p2 + w2
            arg = 'h' if s[a] == a2 else '(tie_back tie_refl tie_meet h)'
            read_thm(f"collapse_{a2}9_{b2}9_{p2}{w2}", src, s, u, v, arg,
                     f"`{a2}^9 {p2} {w2} ~ {b2}^9 {p2} {w2}`: `{src}` read at the relabelled letters")
            done.add(m)
    assert len(done) == 27
    # the three of twelve letters: rewritten by the law, the doubled x in front pulled back three times, then one of
    # the first three read at relabelled letters (the identity, or y and z exchanged)
    yz = {'x': 'x', 'y': 'z', 'z': 'y'}
    twelve = [("P2_TT", 'x' * 12, 'xxxyyy' * 2, None, 'xxxxxxyyyxxx', "P_T'", PERMS[0]),
              ("P2_T'T'", 'x' * 12, 'yyyxxx' * 2, None, 'xxxxxxzzzxxx', "P_T'", yz),
              ("TT_T'T'", 'xxxyyy' * 2, 'yyyxxx' * 2, 'xxxxxxxxxzzz', 'xxxxxxzzzxxx', "T_T'", yz)]
    for (nm, A, B, lto, rto, red, s) in twelve:
        for w in L3:
            if nm != 'P2_TT' and w == 'x': continue        # collapse_P2_T'T', collapse_TT_T'T'
            h = P(comb(list(A + w)), comb(list(B + w)), 'h')
            q = rewrite(h, lhs_to=None if lto is None else lto + w, rhs_to=rto + w)
            for _ in range(3): q = cancel_front(q, 'x')
            w2 = s[w]
            src = f"collapse_{red}" if w2 == 'x' else f"collapse_{red}_{w2}"
            used, a, b, c, d = at[src] if src in at else APART_AT[src]
            assert (img(s, a), img(s, b)) == (''.join(S(q.lhs)), ''.join(S(q.rhs))), (nm, w, a, b)
            read_thm(f"collapse_{nm}_{w}", src, s, A + w, B + w, g.lawsub(q.term),
                     f"`{A} {w} ~ {B} {w}`: the law and the pull-back along the doubled `x` in front give "
                     f"`{''.join(S(q.lhs))} ~ {''.join(S(q.rhs))}`, and `{src}` read at "
                     + ("the same letters" if s is PERMS[0] else "`y` and `z` exchanged") + " ties two letters")
    return sec, cuts, top


DOC = __doc__.split('\n\n    python3')[0].split('\n\n', 1)[1]
DOC2 = ("The pairs of `nine_apart` at `yzy`, `yzz`, `zzx`, `zxz`, `zxx` whose alternating sums differ, and `xyz ~ xxx`, as in\n"
        "`NativeCollapse`: each chain found by the closure of the cube law on strings to the count 7, with the premise\n"
        "pinned and no copy named, and checked term by term.")
DOC4 = ("The separations of `bridge/Path3` with a word W behind, at each written letter W (and P), in collapse form.\n"
        "\n"
        "* `collapse_P_T_<w>`, `collapse_P_T'_<w>`, `collapse_T_T'_<w>`: `x^6 w ~ xxxyyy w`, `x^6 w ~ yyyxxx w`,\n"
        "  `xxxyyy w ~ yyyxxx w`, each a chain of the closure to the count 7 (at `w = x` the last two are\n"
        "  `collapse_P_T'` and `collapse_T_T'`).\n"
        "* `collapse_<a>9_<b>9_<p><w>`: `a^9 p w ~ b^9 p w`, the 27 written instances; one chain of the closure to the\n"
        "  count 11 in each class under the relabellings, read at the others.\n"
        "* `collapse_P2_TT_<w>`, `collapse_P2_T'T'_<w>`, `collapse_TT_T'T'_<w>`: the words of twelve letters. The law\n"
        "  brings both sides to `x^6` in front, the pull-back along the doubled `x` takes it off, and what is left is one\n"
        "  of the first three, read at the same letters or with `y` and `z` exchanged (at `w = x` the last two are\n"
        "  `collapse_P2_T'T'` and `collapse_TT_T'T'`).\n"
        "\n"
        "At a word variable W or P each is a schema: it holds one written member at a time.")
FORMLINE = "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom."


def main():
    t1, n1 = part_apart()
    sec, cuts, n2, top = part_words()
    k2 = len(gp.NAMES)
    sec4, cuts4, top4 = part_contexts()
    n4 = list(gp.NAMES[k2:])
    names = n1 + n2 + n4
    assert len(names) == len(set(names)) and not any(n.startswith('col_') for n in names)
    half = cuts[sum(u in NINE[:4] for (u, v) in PAIRS) - 1]    # the pairs at xxy, xyx, xyy, yyz first, the rest after
    body = lambda sc, nm, part: (f"\nsection {nm}\n{sc.law.block()}\n\n" + "\n".join(sc.text[part]) + f"\nend {nm}\n")
    files, mods = {}, []
    def put(mod, imports, title, doc, text):
        files[mod + '.lean'] = g.header(imports, title, doc + "\n\n" + FORMLINE) + text + "\nend Tristar3\n"
        mods.append(mod)
    put('NativeCollapse', ['NativeSteps'], "Separations in their collapse form at the letters", DOC,
        t1 + body(sec, 'words', slice(None, half)))
    put('NativeCollapseWords', ['NativeCollapse'], "Separations of the words of three letters in their collapse form, "
        "continued", DOC2, body(sec, 'words', slice(half, None)))
    prev = 'NativeCollapseWords'
    put('NativeCollapseContexts', [prev], "The separations with a word behind, at the written letters, in their "
        "collapse form", DOC4, body(sec4, 'contexts', slice(None)))
    # each file names only the theorems it states or its imports state, and keeps to Palomar's 10,000 lines
    bare = {m: re.sub(r'/-.*?-/', '', files[m + '.lean'], flags=re.S) for m in mods}
    own = {m: set(re.findall(r'^theorem (\S+)', bare[m], re.M)) for m in mods}
    assert set().union(*own.values()) == set(names)
    for i, m in enumerate(mods):
        text = files[m + '.lean']
        reach = set().union(*(own[k] for k in mods[:i + 1]))
        cited = set(re.findall(r"[\w.']+", bare[m])) & set(names)
        assert cited <= reach, (m, sorted(cited - reach)[:5])
        assert text.count('\n') <= 10_000, (m, text.count('\n'))
    files['AxiomsCollapse.lean'] = ("module\n\n" + "".join(f"import all {m}\n" for m in mods) + "open Tristar3\n"
                                    + "".join(f"#print axioms {n}\n" for n in names))
    # a theorem whose conclusion names no act (a tie of two letters) is called with its act written, `(tri := tri)`:
    # otherwise Lean reads the act off the premise `h` by unification and writes it as a function of words
    letter = {n for m in mods for (n, st) in re.findall(r'^theorem (\S+)(.*?):=', files[m + '.lean'], re.M | re.S)
              if 'tri' not in st.rsplit(':', 1)[-1]}
    call = re.compile(r"(?<![\w.'`])(" + '|'.join(sorted(map(re.escape, letter), key=len, reverse=True)) + r") (?=tie_)")
    bad = 0
    for f, text in files.items():
        path = os.path.join(HERE, f)
        text = OV['over_var'](text)
        if f != 'AxiomsCollapse.lean':
            text = call.sub(r'\1 (tri := tri) ', text)
        if '--check' in sys.argv:
            if not os.path.exists(path) or open(path, encoding='utf-8').read() != text: print('DIFFERS', f); bad = 1
        else:
            open(path, 'w', encoding='utf-8').write(text)
    forms = len(n1) + len(top) + len(top4)
    print(f"{len(names)} theorems ({len(n1)} + {len(top)} + {len(top4)} collapse forms, {len(names) - forms} "
          f"ties they cite) in {len(mods)} files: " + ' '.join(mods) + ('' if not bad else ' (check failed)'))
    sys.exit(bad)


if __name__ == '__main__': main()
