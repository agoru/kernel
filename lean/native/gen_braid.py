"""Writes `NativeBraidLaw.lean` and `NativeBraidMerge.lean`: the ties of the law of M at its frame, read from the files
of `braid/`, each restated at M's law with its nesting at the frame's letters, and each carried to the merged frame
`(xxz, yyx, zzy)` by one application whose rules are the kernel's theorems there (`Q6Quot`). Run by `gen.py`, which
sets `g` to itself before this file runs.

A tie of M at its frame is a theorem of `braid/` whose statement is `TTie x y z u v`, or one of the ties of `RELS`, at
its section's frame, with words alone as its other variables. Its two words are read off the text of `braid/`. Its
chain is found on strings by `gen.py`'s search, with M's four clauses (`yx ~ xz ~ zy` in front of every word and
behind it) as the rules on strings, and written with the nesting at the frame's letters and at the words they write
(`nest12_tri`, `nest23_tri`). A tie whose words nest at a word variable has no such chain: it is listed (`LEFT`),
and not written. Nothing found here is trusted: Lean checks every term.
"""
import os
import re
import textwrap

BRAID = os.path.join(g.HERE, '..', 'braid')


# M's ties of the TriStar at its frame: `TTie` (`braid/Tri3`), and over the copy of the word in `braid/Letters3` (the
# same four constructors) `StarTie` (`braid/Centre3`, the same clauses as `TTie`), `CenTie` (those clauses with no
# nesting) and `LiftTie` (with the lift in place of the nesting) of `braid/Nest3`: the rules of each are `TTie`'s or
# fewer, so each of their ties is one of `TTie`'s, and its statement is read at the kernel's word by its text
RELS = ('TTie', 'StarTie', 'CenTie', 'LiftTie')
# `QTie` (`braid/Posits3`): the kernel's cube clauses at the frame in front of every word and behind it with the
# nesting at every word and the read-back at every pair; a tie of it whose chain needs no read-back and no nesting at
# a word variable is a theorem of the kernel's law at the same frame, with no merge
KRELS = ('QTie',)


def tokens(s):
    t = re.findall(r'\(|\)|Word\.tri|Word\.[ABC]|[A-Za-z_][A-Za-z0-9_\'.]*', s)
    return ['Word.tri' if k == 'tri' else k for k in t]


# the four functions on words of `braid/`, each a word its definition writes (`braid/Rung3`: `ls`, `rs`; `braid/Levels3`: `pl3`,
# `pr3`): a statement that reads one is read with the word written out, which the kernel's form writes with no
# definition
FUNS = {'Word.tri': lambda a, b, c: g.T(a, b, c), 'ls': lambda a, b, c: g.T(a, b, c), 'rs': lambda a, b, c: g.T(c, a, b),
        'pl3': lambda a, b, c: g.T(a, b, g.T(a, b, g.T(a, b, c))),
        'pr3': lambda a, b, c: g.T(g.T(g.T(c, a, b), a, b), a, b)}


def parse(toks, i):
    if toks[i] == '(':
        assert toks[i + 1] in FUNS, toks[i:i + 5]
        a, j = parse(toks, i + 2)
        b, j = parse(toks, j)
        c, j = parse(toks, j)
        assert toks[j] == ')'
        return FUNS[toks[i + 1]](a, b, c), j + 1
    assert toks[i] not in FUNS and toks[i] != ')', toks[i:i + 5]
    return toks[i], i + 1


ABC = {'Word.A': 'x', 'Word.C': 'y', 'Word.B': 'z'}
BIND = r"[({]([A-Za-z0-9_' ]+) : Word[)}]"    # a word variable, explicit or implicit in `braid/`, is explicit here


def ties():
    """M's ties at its frame with words alone: (module, name, word variables, lhs, rhs, tie, at), in the order of the
    files. A tie that `braid/` states at the letters `(A, C, B)` is read at the frame `(x, y, z)`, of which it is the
    instance (`at` says so); a positive tie (`ETie`) is one of `TTie`'s, with fewer rules. A statement whose words
    `braid/` writes with a function on words, which the kernel's form has no definition of, is not read."""
    out = []
    for f in sorted(os.listdir(BRAID)):
        if not f.endswith('.lean'):
            continue
        src = re.sub(r'/-.*?-/', '', open(os.path.join(BRAID, f), encoding='utf-8').read(), flags=re.S)
        for m in re.finditer(r'^(?:private )?theorem ([^\s:({]+)(.*?):=', src, re.S | re.M):
            name, sig = m.group(1), m.group(2)
            pat = r'\b(%s) (x y z|Word\.A Word\.C Word\.B)\b|\b(ETie)\b' % '|'.join(RELS + KRELS)
            hit = list(re.finditer(pat, sig))
            if len(hit) != 1:
                continue
            rel, frame = (hit[0].group(1), hit[0].group(2)) if hit[0].group(1) else ('ETie', '')
            head, body = sig[:hit[0].start()], sig[hit[0].end():]
            vs = re.findall(BIND, head)
            if re.sub(BIND, '', head).strip().rstrip(':').strip():
                continue
            toks = [ABC.get(k, k) for k in tokens(body)] if frame.startswith('Word') else tokens(body)
            try:
                lhs, i = parse(toks, 0)
                rhs, j = parse(toks, i)
            except AssertionError:
                continue
            if j != len(toks):
                continue
            at = ' at `(A, C, B)` in `braid/`' if frame.startswith('Word') else ''
            # a frame letter bound by the theorem itself is the frame: the section's variable here
            out.append((f[:-5], name, [v for v in ' '.join(vs).split() if v not in 'xyz'], lhs, rhs, rel, at))
    return out


MNAMES = (['tie_refl', 'tie_meet', 'tie_cong'] + [f'tie_N12_{c}' for c in 'xyz'] + [f'tie_N23_{c}' for c in 'xyz']
           + ['tie_M_F1', 'tie_M_F2', 'tie_M_B1', 'tie_M_B2'])
MRULES = [g.Rule(['y', 'x'], ['x', 'z'], 'tie_M_F1', 'tie_M_B1'), g.Rule(['x', 'z'], ['z', 'y'], 'tie_M_F2', 'tie_M_B2')]
MLAW = (g.FORM + "\n" + g.nhyps('xyz') + "\n"
         + "\n".join(f"  ({n} : {g.all_w('w', l, r)})" for n, l, r in [
             ('tie_M_F1', g.T('y', 'x', 'w'), g.T('x', 'z', 'w')), ('tie_M_F2', g.T('x', 'z', 'w'), g.T('z', 'y', 'w')),
             ('tie_M_B1', g.T('w', 'y', 'x'), g.T('w', 'x', 'z')), ('tie_M_B2', g.T('w', 'x', 'z'), g.T('w', 'z', 'y'))]))
XM, YM, ZM = g.T('x', 'x', 'z'), g.T('y', 'y', 'x'), g.T('z', 'z', 'y')
AT = {'tie_refl': 'tie_refl', 'tie_meet': 'tie_meet', 'tie_cong': 'tie_cong',
      'tie_M_F1': g.kcall('mq_F1'), 'tie_M_F2': g.kcall('mq_F2'), 'tie_M_B1': g.kcall('mq_B1'), 'tie_M_B2': g.kcall('mq_B2')}
for _k in ('12', '23'):
    for _c in 'xyz':
        AT[f'tie_N{_k}_{_c}'] = g.kcall(f'mq_N{_k}_{_c.upper()}')


HYPLETTERS = {'tie_refl': '', 'tie_meet': '', 'tie_cong': '', 'tie_M_F1': 'xyz', 'tie_M_F2': 'xyz', 'tie_M_B1': 'xyz',
              'tie_M_B2': 'xyz', **{f'tie_N{k}_{c}': c for k in ('12', '23') for c in 'xyz'}}


def letters(t):
    """the frame's letters a word writes: those of its statement are the section's variables it takes"""
    return ({t} & set('xyz')) if g.sym(t) else letters(t[1]) | letters(t[2]) | letters(t[3])


def wrap(text, width=118):
    """the paragraph filled to the width, with no line break inside a span of code"""
    keep = re.sub(r'`[^`]*`', lambda m: m.group(0).replace(' ', '\0'), text)
    return textwrap.fill(keep, width).replace('\0', ' ')


def subst(t, m):
    return m.get(t, t) if g.sym(t) else g.T(subst(t[1], m), subst(t[2], m), subst(t[3], m))


LEFT = []
law, merged, names, kern = [], [], [], []
for mod, name, vs, lhs, rhs, rel, at in ties():
    nm = f'{mod}_{name}'
    if rel in KRELS:
        try:
            proof = g.prove(g.lawenv(), lhs, rhs, g.LAWRULES)
        except KeyError as e:
            LEFT.append((mod, name, rel, f'the nesting at the word variable {e.args[0]}'))
            continue
        binders = ' '.join(f'({v} : Word)' for v in vs)
        kern.append(g.thm(f'kernel_{nm}', binders, lhs, rhs, proof, g.LAWNAMES,
                          f"`{name}` of `braid/{mod}` (a tie of `{rel}`), at the kernel's law at the same frame"))
        names.append(f'kernel_{nm}')
        continue
    try:
        proof = g.prove(g.lawenv(), lhs, rhs, MRULES)
    except KeyError as e:
        LEFT.append((mod, name, rel, f'the nesting at the word variable {e.args[0]}'))
        continue
    binders = ' '.join(f'({v} : Word)' for v in vs)
    law.append(g.thm(f'Braid.{nm}', binders, lhs, rhs, proof, MNAMES,
                     f"`{name}` of `braid/{mod}` (a tie of `{rel}`{at}), at M's law with its nesting at the frame's letters").replace(
                         f'theorem Braid.{nm}', f'theorem {nm}'))
    m = {'x': XM, 'y': YM, 'z': ZM}
    used = g.USED[f'Braid.{nm}']
    seen = letters(lhs) | letters(rhs) | {c for k in used for c in HYPLETTERS[k]}
    term = (f"Braid.{nm}" + ''.join(f" ({c} := {g.L(m[c])})" for c in 'xyz' if c in seen) + "\n    "
            + "\n    ".join(AT[k] for k in used) + ''.join(f' {v}' for v in vs))
    ml, mr = subst(lhs, m), subst(rhs, m)
    merged.append(g.thm(f'merge_{nm}', binders, ml, mr, g.P(ml, mr, term), g.LAWNAMES,
                        f"`{name}` of `braid/{mod}` at the merged frame, by one application of `Braid.{nm}`"))
    names += [f'Braid.{nm}', f'merge_{nm}']

LEFTN = ', '.join(f"`{n}` of `{m}`" for m, n, r, _ in LEFT if r not in KRELS)
KLEFT = ', '.join(f"`{n}` of `{m}`" for m, n, r, _ in LEFT if r in KRELS)
PARA = wrap(f"""Each theorem is one of M's ties of the TriStar at its frame with words alone, its two words read off the text of `braid/` (`gen_braid.py`), in the namespace `Tristar3.Braid` and named by its module and its name in `braid/`. The ties are those of `TTie` (`braid/Tri3`) and, over the copy of the word in `braid/Letters3` (the same four constructors, so the same text), of `StarTie` (`braid/Centre3`, the same clauses), `CenTie` (the clauses with no nesting) and `LiftTie` (the lift in place of the nesting) of `braid/Nest3`, and the positive tie `ETie` (the form with the nesting at every word): the rules of each are `TTie`'s or fewer. A tie that `braid/` states at the letters `(A, C, B)` is written at the frame `(x, y, z)`, of which the stated one is the instance. A tie whose chain nests at a word variable is not written here ({LEFTN}): the kernel has the nesting at every word as a conditional on the nesting at one letter at the two dual places (`nest12_of_out`, `nest23_of_out`).""", 118)
g.FILES['NativeBraidLaw.lean'] = g.header(['NativeSteps'], "The ties of the law of M at its own law, with the nesting at the frame's letters", f"""\
The law of M at a frame `(x, y, z)`, its words read as the 3+1 (the act the centre, its first and last places the dual
legs, its middle place the self-dual leg): the form, the nesting at the frame's three letters, and M's clauses
`y x ~ x z ~ z y` in front of every word (`tie_M_F1`, `tie_M_F2`) and behind it (`tie_M_B1`, `tie_M_B2`): 13 rules,
each a hypothesis over `R`. The tie of `braid/Tri3` (`TTie`) nests at every word; here the nesting is at the three
letters alone, and at a word they write by the lift of nesting (`nest12_tri`, `nest23_tri`).

{PARA}

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.""").replace(
    "namespace Tristar3\n", "namespace Tristar3.Braid\n") + "\nsection\nvariable {x y z : Word} {R : Word → Word → Prop}\n" \
    + MLAW + "\n\n" + "\n".join(law) + "\nend\n\nend Tristar3.Braid\n"
g.FILES['NativeBraidMerge.lean'] = g.header(['NativeBraidLaw', 'Q6Quot'], "The ties of the law of M carried to the merged frame", f"""\
Each of M's ties at its own law (`NativeBraidLaw`), read at the merged frame `(X, Y, Z) = (xxz, yyx, zzy)` by one
application: its rules there are the kernel's theorems at that frame (`Q6Quot`): the form is the kernel's own, the
nesting at `X`, `Y`, `Z` is `mq_N12_*`, `mq_N23_*`, and M's four clauses are `mq_F1`, `mq_F2`, `mq_B1`, `mq_B2`.
So each of M's ties of the TriStar at its frame with words alone, but those of the nesting at every word, is a
theorem of the kernel's law at the merged frame, `merge_<module>_<name>`. A clause behind M's, where a chain uses
one, reaches the kernel's pull-back behind through `mq_B1` and `mq_B2`.

Beside them, the ties of `QTie` (`braid/Posits3`, the kernel's cube clauses at the frame with the nesting at every
word and the read-back at every pair): each of its ties at its frame with words alone whose chain needs neither is a
theorem of the kernel's law at the same frame, with no merge, `kernel_<module>_<name>`. Its ties of the nesting at
every word ({KLEFT}) are not written.

This is one direction: a tie of M holds at the merged frame. That the merged frame ties no two words that M keeps
apart is not stated here.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.""") \
    + "\nsection\n" + g.LAW + "\n\n" + "\n".join(merged + kern) + "\nend\n\nend Tristar3\n"
THEOREMS = names
