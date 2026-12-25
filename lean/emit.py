"""The emitter of the kernel: it writes every file of ternary/ from its own fixed text and the data of modules/, written
in T++, the kernel's data format and this emitter's grammar.

    python3 -I emit.py            the files of ternary/ written, and the kernel's roots in lakefile.toml
    python3 -I emit.py --check    nothing written: each file of ternary/, and the folder's list of files, compared byte
                                  for byte with what this writes; the kernel's roots in lakefile.toml too
    python3 -I emit.py --alt DIR  the laws that are not the tree's written to DIR/<law>/, for check.sh to build
    python3 -I emit.py --rules    the rules of the tree's law, each hypothesis over `R` on a line of its own, in the
                                  prelude's order, for check.sh to compare with `Least` (`bridge/Least3`)

The kernel is what this file can write, and nothing else. It writes:

* the prelude, `ternary/Prelude3.lean`, fixed text: the word, an inductive type of the three letters `A`, `B`, `C` and
  the act `tri`, and the law, a block of `variable`s: the frame `(x, y, z)`, a relation `R` on words (at the twin's pull
  law, a relation of each twist too), and each of the law's rules a hypothesis over them. No relation is defined: the
  kernel names no least relation, so no statement of the kernel can take a tie as a premise and read it at another
  relation. Its rules are the list `law(name)` writes, once: the relation's own (the form), the nesting at a letter, a
  side's six clauses in front of every word, and a demand. The side is Q6 (`b.aaa.w ~ aaa.c.w`) or its twin (`a.bbb.w ~
  ccc.a.w`); the demand is the pull-back along the contexts of a doubled letter, in front and behind (undo and odnu, a
  rule of one premise each), or the square (the six clauses behind every word too, and `x^6 ~ y^6 ~ z^6` in front and
  behind: every rule an identity). At the Q6 side no map of the frame is a rule: the law at a relabelled frame or at a
  frame of powers is a theorem read at a frame (`at`, below). The twin's pull law assumes the three twists of the frame
  besides, each a relation of its own. The tree's law is the one `modules/kernel.tpp` names, the pull law at the Q6
  side; the other three are written by `--alt` alone;
* the derived rules (`HORN`), fixed text: each a theorem over the same `R`, its premises facts of `R` itself;
* the closed ties of the T++ source of each module, each a theorem `R u v` at words, with its proof. Every file writes
  the law's block again, and each theorem names, by `include ... in`, the rules its chain applies (through the derived
  rules and the theorems it cites too), in the order of the law; a derived rule or a theorem is cited at those rules.
  So each theorem's statement is: for every frame and every relation `R` that holds the rules it names, `R u v`.

The data is written in T++ (`tpp.py`, which reads it and gives this file each module as a tree): modules/kernel.tpp
names the tree's law and the modules in their order, and modules/<Module>/<Module>.tpp, or
modules/<Module>/<Module>.<law>.tpp where a law has chains of its own, is the source of one module. Its grammar is all
a closed tie can be:

    W      ::= x | y | z | V | [W W W]               in a row: a letter of the frame, a variable of the row, the act
             | x | y | z | V | _ | [W W W]           in a proof, with a hole that Lean fills by unification
    PROOF  ::= RULE(W)                               a clause of the side or of the square, at a word
             | NEST(W, W, W, W)                      the nesting at a letter (`tie_N12_*`, `tie_N23_*`)
             | PULL(PROOF)                           the pull-back along the context of a doubled letter
                                                     (`tie_pbF_*`, `tie_pbB_*`), at the pull law
             | OWN(...)                              `tie_refl` at a word, `tie_meet` at two proofs, `tie_cong` at three
             | HORN(PROOF... | W...)                 a derived rule (`HORN`): back, trans, the lift at a letter, push
             | THEOREM(W... | PROOF...)              a closed tie written earlier at its words, or a derived rule
                                                     written earlier at proofs of its premises
             | at(FRAME, THEOREM, W... | PROOF...)   the same, read at a frame declared before
             | premise(K)                            the K-th premise of the row, in a derived rule's proof alone
    row    ::= (NAME): V, ... in Word, W ~ W, ... : W ~ W     a theorem: its variables, the premises of a derived rule
                                                     (each a tie of `R`; each variable is in one, and the proof is a
                                                     chain from them), its tie; a doc of `--` lines above it
    item   ::= ties, its rows, then proof and one line (NAME) PROOF a row, in the rows' order
    line   ::= section TEXT  |  horn NAME  |  frame NAME: W, W, W  with  image RULE := THEOREM  lines
                                                     a frame: the three words its letters are read as, words of the
                                                     letters alone, and for each rule that names a letter the theorem
                                                     written before that is its image, or a rule of the law when the
                                                     words are letters (checked equal to the rule with each letter
                                                     replaced by its word): a closed tie, or for a rule with a premise
                                                     a derived rule from that premise read so
    module ::= -- T++ 0.1, module NAME, uses A, B, the module's doc in `--` lines, then its lines and items

`tpp.py` reads a source only when it is written as `tpp.py` writes it, so each content has one writing. Every word and
proof is parsed into a tree and printed from it; a rule, a derived rule or a theorem is named only by a key of the
fixed tables or of the rows written before it. A variable is a name the row declares (a word, its binder `(V :
Word)`); a name is letters, digits, `_` and `'` in a closed pattern, and none of the reserved words below; a doc is
text with no comment marker, written with a space on each side in the Lean, so no text of the data touches a marker;
a line of no form of T++ (data of another shape, which `tpp.py` writes as a line of JSON) is refused.

Every rule of the law is read off its text as a Horn clause of `R` (and of the twists' relations `Φt*` at the twin's
pull law): ties in, one tie out. A rule of another form (a conclusion that is not a tie, a denial among them, or a
premise that is not a tie) stops the run, so no rule of the law concludes a denial. Rules may take premises (the
pull-backs); a theorem is a chain applying them, forward, and concludes a tie of `R`. Nothing else has a form here: no
definition; no binder of a relation or of a proposition but the law's (`R`, the twists' relations and its rules, from
the fixed table) and the premises of the derived rules (the fixed ones, and those the data writes, two words each), each
a tie of `R`, so the data writes no hypothesis but a tie; no type but the word (no type variable, no universe, no other
inductive type: `Type`, `Sort` and `Prop` are reserved, and the data binds a variable only as a word), no list and no
map, no recursor, `casesOn`, `noConfusion` or `match`, no `Classical`, `False`, `Empty`, `Eq` or `Nat`, and no map on
words: a statement at another frame than `(x, y, z)` is a theorem read at a frame, its letters passed as three words and
each of its rules as the theorem the frame lists, a closed tie or, for a rule with a premise, a derived rule from that
premise. The kernel's files are `prelude` files that import only each other, so none of those constants exists in their
environment either. Lean builds the word's recursor in the background, as for every inductive type; no form here writes
it. A chain is replayed as the data writes it: nothing is searched or picked here. A proof is a term: it has no `by`, so
no tactic (`induction`, `cases`, `simp`) has a form either, and every kernel file is a `module` file. An entry outside
the grammar cannot be written, and the run stops on it."""
import os
import re
import sys
import textwrap

import types

# T++'s reader, beside this file, read as source by its path: no folder of the tree is on sys.path, so no file beside
# this one is imported in place of a module of the standard library, and no bytecode cache is read
_TPP = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tpp.py')
tpp = types.ModuleType('tpp')
tpp.__file__ = _TPP
sys.modules['tpp'] = tpp
exec(compile(open(_TPP, encoding='utf-8').read(), _TPP, 'exec'), tpp.__dict__)

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'modules')
OUT = os.path.join(HERE, 'ternary')
L3 = ('x', 'y', 'z')
NAME = re.compile(r"^[A-Za-z][A-Za-z0-9_']*$")
RESERVED = set(L3) | {'R', 'Word', 'Tie', 'include', 'omit', 'fun', 'theorem', 'def', 'end', 'by', 'at', 'in', 'if', 'then', 'else',
                      'do', 'let', 'have', 'show', 'from', 'match', 'with', 'Type', 'Prop', 'Sort', 'sorry', 'admit',
                      'axiom', 'variable', 'section', 'namespace', 'open', 'import', 'Classical', 'False', 'Empty',
                      'propext', 'Quot'}


class Unwritable(Exception):
    """an entry outside the grammar: it has no form here"""


def third(a, b):
    return next(c for c in L3 if c not in (a, b))


# ---- the law: its rules, each a hypothesis over the relation `R` (and the twists' relations at the twin's pull law),
# written in every file of the kernel
CL = [(a, b, third(a, b)) for a in L3 for b in L3 if b != a]   # at letter a, b and its image c under a's duality


# The law. The emitter writes four laws, a demand and a side each, and the tree is built at the one modules/kernel.tpp
# names; every other is built too and stays buildable. All share the relation's own rules (the form), the nesting at a
# letter and the side's six clauses in front of every word.
#   the demand
#     pull       the pull-back along the contexts of a doubled letter alone, each context assumed: in front `[c c _]`
#                and behind `[_ c c]` (push-forward along a context is the congruence; the pull-back is a rule with one
#                premise; the saturation along a context ties a word to itself alone, so it is not written). The
#                clauses behind and the square are theorems. No map of the frame is a rule at the Q6 side: a
#                relabelling of the frame and a frame of powers are read by instantiation (`frame`, `at`), so the
#                law's self-similarity is a family of theorems, not an assumption. At the twin the three twists of the
#                frame are assumed besides (`TWISTS`).
#     square     identity-only: the clauses behind every word too, and the square `x^6 ~ y^6 ~ z^6` at every ordered
#                pair of letters (the permutation family of one link), in front and behind. Every rule an identity.
#   the side
#     (Q6)       the cube clauses P1, `b.aaa ~ aaa.c`: the law's name is the demand alone.
#     twin       the twin's clauses T1, `a.bbb ~ ccc.a`: the law's name ends in `-twin`. The sources of modules/ are
#                ties of the Q6 side, so a twin law is its prelude alone. X, the meet of Q6 and the twin each with its
#                square, is no law here: a tie of X is a tie of each.
# In each clause `a` is a letter, `b` another and `c` the third, the image of `b` under `a`'s duality.
# Each rule: its name, the name of its hypothesis in every theorem that uses it, its type over the relation `R` (or over
# a twist's relation), and its kind. A rule with no premise is applied at words, a rule with a premise at proofs.
LAWS = ('pull', 'square', 'pull-twin', 'square-twin')
# The twists of the frame, the relabellings that keep one letter: a map's name, its relation, and the image of each
# letter. Assumed by the twin's pull law alone, where no word carries a twist; at the Q6 side the cube carries it at
# each written premise (`loads_tied_third_*`, `native/NativeLoads`), and the law at a relabelled frame is the law (`Q6`'s
# frames).
TWISTS = [('tx', 'Φtx', {'x': 'x', 'y': 'z', 'z': 'y'}), ('ty', 'Φty', {'x': 'z', 'y': 'y', 'z': 'x'}),
          ('tz', 'Φtz', {'x': 'y', 'y': 'x', 'z': 'z'})]
# The copy `a -> a^5` is a rule of no law here and no relation of any file: the law at the frame of the fifth powers is
# a theorem (`Q6Frame5`), so a closed tie carried along the copy is a tie read at a frame, and a premise carried along it
# is another premise, written out.


def carried(maps):
    """the rules of each map read as a relation of its own: its letter images, its carry through the act, its
    push-forward, its pull-back and its saturation"""
    r = []
    for (m, F, img) in maps:
        for c in L3:
            r.append((f'tie_{m}_{c}', f'{F} {c} {img[c]}', 'M'))
        r.append((f'tie_{m}_act', f"∀ {{u u' c c' v v' : Word}}, {F} u u' → {F} c c' → {F} v v' → "
                                  f"{F} (Word.tri u c v) (Word.tri u' c' v')", 'M'))
        r.append((f'tie_{m}_pf', f"∀ {{u v u' v' : Word}}, R u v → {F} u u' → {F} v v' → R u' v'", 'T'))
        r.append((f'tie_{m}_pb', f"∀ {{u v u' v' : Word}}, {F} u u' → {F} v v' → R u' v' → R u v", 'T'))
        r.append((f'tie_{m}_sat', f"∀ {{u u' u'' : Word}}, {F} u u' → {F} u u'' → R u' u''", 'T'))
    return r


def law(name):
    r = []
    r.append(('tie_refl', '∀ (w : Word), R w w', 'own'))
    r.append(('tie_meet', '∀ {s a c : Word}, R s a → R s c → R a c', 'own'))
    r.append(('tie_cong', "∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')",
              'own'))
    for c in L3:
        r.append((f'tie_N12_{c}', f'∀ (a b d e : Word), R (Word.tri (Word.tri a b {c}) d e) (Word.tri a (Word.tri b {c} d) e)',
                  'N'))
    for c in L3:
        r.append((f'tie_N23_{c}', f'∀ (a b d e : Word), R (Word.tri a (Word.tri b {c} d) e) (Word.tri a b (Word.tri {c} d e))',
                  'N'))
    demand, side = (name.split('-') + ['q6'])[:2]
    if demand not in ('square', 'pull') or side not in ('q6', 'twin') or name not in LAWS:
        raise Unwritable(f'{name!r} is no law of the emitter')
    front, behind = [], []
    for (a, b, c) in CL:
        if side == 'q6':   # b.aaa ~ aaa.c
            front.append((f'tie_F_{b}{a * 3}', f'(Word.tri {b} {a} (Word.tri {a} {a} w))', f'(Word.tri {a} {a} (Word.tri {a} {c} w))'))
            behind.append((f'tie_B_{b}{a * 3}', f'(Word.tri (Word.tri w {b} {a}) {a} {a})', f'(Word.tri (Word.tri w {a} {a}) {a} {c})'))
        else:              # a.bbb ~ ccc.a
            front.append((f'tie_TF_{a}{b * 3}', f'(Word.tri {a} {b} (Word.tri {b} {b} w))', f'(Word.tri {c} {c} (Word.tri {c} {a} w))'))
            behind.append((f'tie_TB_{a}{b * 3}', f'(Word.tri (Word.tri w {a} {b}) {b} {b})', f'(Word.tri (Word.tri w {c} {c}) {c} {a})'))
    for (n, lhs, rhs) in front:
        r.append((n, f'∀ (w : Word), R {lhs} {rhs}', 'F'))
    if demand == 'square':
        for (n, lhs, rhs) in behind:
            r.append((n, f'∀ (w : Word), R {lhs} {rhs}', 'B'))
        six = lambda l: f'(Word.tri {l} {l} (Word.tri {l} {l} (Word.tri {l} {l} W)))'
        bsix = lambda l: f'(Word.tri (Word.tri (Word.tri W {l} {l}) {l} {l}) {l} {l})'
        for (p, q, _) in CL:   # the square at every ordered pair of letters: the orbit of `x^6 ~ y^6` under the frame's
            r.append((f'tie_SF_{p}_{q}', f'∀ (W : Word), R {six(p)} {six(q)}', 'S'))   # permutations, none chosen
        for (p, q, _) in CL:
            r.append((f'tie_SB_{p}_{q}', f'∀ (W : Word), R {bsix(p)} {bsix(q)}', 'S'))
    else:   # the pull-back along each context of a doubled letter, then, at the twin, the triplet along each twist
        for c in L3:
            r.append((f'tie_pbF_{c}', f'∀ {{u v : Word}}, R (Word.tri {c} {c} u) (Word.tri {c} {c} v) → R u v', 'PC'))
        for c in L3:
            r.append((f'tie_pbB_{c}', f'∀ {{u v : Word}}, R (Word.tri u {c} {c}) (Word.tri v {c} {c}) → R u v', 'PC'))
        if side == 'twin':
            r += carried(TWISTS)
    return r


def phis(name):
    """the relations of the maps a law writes beside `R`: the twists, at the twin's pull law alone"""
    return [F for (_, F, _) in TWISTS] if name == 'pull-twin' else []


# the sections of the prelude, by kind of rule
GROUPS = {'own': "The relation's own rules (the form)",
          'N': 'The nesting at a letter (N)',
          'F': 'The six clauses in front of every word',
          'B': 'The six clauses behind every word',
          'S': 'The square, `x^6 ~ y^6 ~ z^6`, at every ordered pair of letters, in front of every word and behind',
          'PC': 'The pull-back along a context, a doubled letter in front and behind',
          'M': 'The twists, each a relation of its own: its letter images, carried through the act',
          'T': 'The push-forward, the pull-back and the saturation along each twist'}


def horn(n, h):
    """a rule read off its text: `∀ (vs : Word), R a b → ... → R u v` (or its variables in braces), as its variables,
    its premises and its conclusion, each a tie of `R` at two words. A rule of another form is no Horn clause of `R` and
    is refused, so no rule of the law concludes a denial or anything but a tie, and none takes a premise but a tie"""
    m = re.fullmatch(r'∀ [({]([^(){}]*) : Word[)}], (.*)', h)
    vs, body = (m.group(1).split(), m.group(2)) if m else ([], h)
    toks = re.findall(r'\(|\)|→|[^\s()→]+', body)
    rels = ['R'] + PHIS
    def term(i):
        if i < len(toks) and toks[i] in vs + list(L3):
            return toks[i], i + 1
        if toks[i:i + 2] != ['(', 'Word.tri']:
            raise Unwritable(f'the rule {n} is not a Horn clause of R: {" ".join(toks[i:i + 3])} is not a word')
        out, i = ['tri'], i + 2
        for _ in range(3):
            a, i = term(i)
            out.append(a)
        if toks[i:i + 1] != [')']:
            raise Unwritable(f'the rule {n} is not a Horn clause of R: an act with other than three words')
        return out, i + 1
    ties, i = [], 0
    REL[n] = []
    while True:
        if toks[i:i + 1] == [] or toks[i] not in rels:
            raise Unwritable(f'the rule {n} is not a Horn clause of R: {" ".join(toks[i:i + 3])} is not a tie, '
                             f'and each premise and the conclusion is R at two words (or a map of the law at two words)')
        REL[n].append(toks[i])
        a, i = term(i + 1)
        b, i = term(i)
        ties.append((a, b))
        if i == len(toks):
            break
        if toks[i] != '→':
            raise Unwritable(f'the rule {n} is not a Horn clause of R: {toks[i]} after a tie')
        i += 1
    return vs, ties[:-1], ties[-1]


def tleaves(f):
    """the leaves of a rule read as a Horn clause, or of a statement: its premises and its conclusion"""
    return set().union(*(leaves(a) | leaves(b) for a, b in f[1] + [f[2]]))


def select(name):
    """the law the emitter writes: the tables below are read off it"""
    global LAW, RULES, NEST, READ, RANK, TIES, FRAMED, FORM, PHIS, REL
    LAW = law(name)
    PHIS, REL = phis(name), {}
    RANK = {n: i for i, (n, _, _) in enumerate(LAW)}                       # the order of the hypotheses
    RULES = {n: 1 for (n, _, k) in LAW if k in ('F', 'B', 'S')}             # a rule at one word
    NEST = {n: 4 for (n, _, k) in LAW if k == 'N'}                          # at four words, nested at a letter
    READ = {n: ('P',) for (n, _, k) in LAW if k == 'PC'}                    # a rule with one premise
    FORM = {n: horn(n, h) for (n, h, k) in LAW}                             # each rule a Horn clause of `R`
    TIES = {n: FORM[n] for (n, _, k) in LAW if set(L3) & tleaves(FORM[n])}   # a rule that names a letter
    FRAMED = [n for n in TIES if set(REL[n]) == {'R'}]                      # of them, the ties of `R` alone



def law_block():
    """the law as Lean reads it in every file: the frame, the relation `R` and each rule a hypothesis over `R`"""
    return ('variable {x y z : Word} {R : Word → Word → Prop}'
            + (f' {{{" ".join(PHIS)} : Word → Word → Prop}}' if PHIS else '') + '\n'
            + ''.join(f'  ({n} : {h})\n' for (n, h, _) in LAW))


def include(uses):
    """the hypotheses a theorem names, in the order of the law: `include ... in` before it"""
    return f'include {" ".join(sorted(uses, key=RANK.__getitem__))} in\n' if uses else ''


def applied(n, uses):
    """a theorem written before, applied at the hypotheses it names, in the order of the law"""
    return ' '.join([n] + sorted(uses, key=RANK.__getitem__))


# ---- the derived rules: fixed text, each a theorem over the same `R` and the hypotheses it names; its signature (the
# kinds of its arguments after the hypotheses) and the rules it names
HORN = {
    'tie_back': ('theorem tie_back {a b : Word} (h : R a b) : R b a := tie_meet h (tie_refl a)\n', ('P',),
                 {'tie_refl', 'tie_meet'}),
    'tie_trans': ('theorem tie_trans {a b c : Word} (h : R a b) (k : R b c) : R a c :=\n'
                  '  tie_meet (tie_back tie_refl tie_meet h) k\n', ('P', 'P'), {'tie_refl', 'tie_meet'}),
}
for _c in L3:
    HORN[f'tie_lift_{_c}'] = (
        f'/-- the lift at the letter `{_c}`: `[[a b {_c}] d e] ~ [a b [{_c} d e]]` -/\n'
        f'theorem tie_lift_{_c} (a b d e : Word) :\n'
        f'    R (Word.tri (Word.tri a b {_c}) d e) (Word.tri a b (Word.tri {_c} d e)) :=\n'
        f'  tie_trans tie_refl tie_meet (tie_N12_{_c} a b d e) (tie_N23_{_c} a b d e)\n', ('w',) * 4,
        {'tie_refl', 'tie_meet', f'tie_N12_{_c}', f'tie_N23_{_c}'})
HORN['tie_push'] = ('/-- congruence in the last place, with the first two kept -/\n'
                    'theorem tie_push {a b u v : Word} (h : R u v) : R (Word.tri a b u) (Word.tri a b v) :=\n'
                    '  tie_cong (tie_refl a) (tie_refl b) h\n', ('P',), {'tie_refl', 'tie_cong'})
PRIMS = {'tie_meet': ('P', 'P'), 'tie_cong': ('P', 'P', 'P'), 'tie_refl': ('w',)}


# ---- the prelude: fixed text
DOC_HEAD = '''# The cube law: the word and the law

The carrier of `ternary/` and its one law, the cube law, and nothing else. Every other file of `ternary/` is written from this one and
the T++ sources of `modules/` by `emit.py`, whose grammar has no form for a definition, a recursor, `False`, `Empty` or
`Classical`, and no hypothesis but the law's rules and the premises of its derived rules.

**The word** is the inductive type of the three letters `A`, `B`, `C` and the act `tri`: three and one. Lean builds its
recursor in the background; no file of the kernel names it.

**The law** is a block of `variable`s: a frame `(x, y, z)` of three words, a relation `R` on words (at the twin's pull
law, a relation of each twist too, below), and each rule a hypothesis over them. No relation is defined here, least or
other. Every theorem of the kernel says: for every frame and every relation `R` that holds the rules it names, `R u v`.
Its proof is a chain of those rules read at that one `R`; a premise of a derived rule is a fact of that `R` and yields
only another tie of that `R`, so no statement of the kernel reads a tie at another relation.

**The form**: the frame of three words, the law stated at every frame; the relation `R`, every
theorem stated at every `R` that holds the rules; and the relation's own rules, reflexivity (`tie_refl`), the meet
(`tie_meet`: from `s ~ a` and `s ~ c`, `a ~ c`) and the congruence of the act (`tie_cong`).

**The rules**, assumed: the nesting at a letter, `[[a b c] d e] ~ [a [b c d] e] ~ [a b [c d e]]` with `c` one of
the three letters (`tie_N12_*`, `tie_N23_*`); the side's six clauses in front of every word; and the demand. In each
clause `a` is a letter, `b` another and `c` the third.
'''

DOC_SIDE = {
    'q6': '''
**The side, this law: Q6**. The cube clauses (P1), `b.aaa.w ~ aaa.c.w` (`tie_F_*`). The other side the
emitter writes is the twin (T1), `a.bbb.w ~ ccc.a.w`; X, the meet of the two each with its square, is the third.
''',
    'twin': '''
**The side, this law: the twin**. The twin's clauses (T1), `a.bbb.w ~ ccc.a.w` (`tie_TF_*`). The other
side the emitter writes is Q6 (P1), `b.aaa.w ~ aaa.c.w`; X, the meet of the two each with its square, is the third.
The sources of `modules/` are ties of the Q6 side: under this law the kernel is this
file.

**The twists, at the twin's pull law**, assumed. The three twists of the frame, the relabellings that keep one letter
(`Φtx`, `Φty`, `Φtz`), each a relation of its own, given by its three letter images and carried through the act
(`tie_t*_x`, `tie_t*_y`, `tie_t*_z`, `tie_t*_act`), with its push-forward (`tie_t*_pf`), its pull-back (`tie_t*_pb`)
and its saturation (`tie_t*_sat`: two images of one word are tied). At the Q6 side the cube carries a twist at a
written premise (`loads_tied_third_*`, `native/NativeLoads`) and the law at a relabelled frame is the law, so no twist is
a rule there; at the twin no word carries one, and the theorems of `native/` read them there. One relation for
two maps would, by the saturation, tie a word to its relabelling, so each twist has a relation of its own.
''',
}

DOC_LAW = {
    'pull': '''
**The demand, this law: the pull-back along the contexts of a doubled letter**. The context of a doubled letter,
`[c c _]` in front and `[_ c c]` behind, is listed, and its pull-back is assumed: from `[c c u] ~ [c c v]`,
`u ~ v` (in front, undo, `tie_pbF_*`), and from `[u c c] ~ [v c c]`, `u ~ v` (behind, odnu, `tie_pbB_*`), a rule with
one premise each. The push-forward along a context is the congruence (`tie_cong`); the saturation along a context ties
a word to itself alone, so it is not written. One letter is no context of the act, since a word has an odd count of
letters: the doubled letter is the narrowest. The contexts are listed because a pull-back along a map that folds adds
ties: along `a -> a^3`, `a^3 a^3 = a^6` is tied to `b^6`, and so `[a a w]` to `[b b w]`.

At the Q6 side the six clauses behind every word (from the front clauses, N and the pull-back behind) and the square,
in front and behind (from the clauses, N and the pull-back in front, or behind), are theorems (`Q6`). The other demand
the emitter writes, `square`, has the clauses behind and the square in place of the pull-backs, every rule an identity:
a law that cannot carry the separations between scales in the kernel's form.

Its rules sorted as one 3+1:

| slot | prelude item | rule | names |
|---|---|---|---|
| +1 | the form | the nesting at a letter (N) | `tie_N12_*`, `tie_N23_*` |
| SD | self | the side's six clauses in front | `tie_F_*` |
| D | undo | the pull-back along a doubled letter in front | `tie_pbF_*` |
| D' | odnu | the pull-back along a doubled letter behind | `tie_pbB_*` |
''',
    'square': '''
**The demand, this law: the square**. The side's six clauses behind every word too
(`tie_B_*`, `tie_TB_*`), and the square `x^6 ~ y^6 ~ z^6` at every ordered pair of letters, `p^6 ~ q^6` for each
`p` and each other letter `q`, in front of every word and behind (`tie_SF_*`, `tie_SB_*`): the family of one link
under the permutations of the frame, so no link is chosen and no letter is a hub. Every rule is an identity. The tree's
law, `pull`, has the pull-back along a doubled letter in front and behind in their place, with the clauses behind and
the square its theorems: an identity-only law cannot carry the separations between scales in the kernel's form.
''',
}

# Written at the Q6 side's pull law alone: at the twin the three twists are rules of the law.
DOC_SELFSIM = '''
**Self-similarity, by instantiation**. At the Q6 side no map of the frame is a rule. The law is stated at
every frame, so a theorem read at another frame is one application: its letters passed as three words and each rule it
names as that rule's image there. At a relabelling of the frame the image of each rule is a rule (`Q6`: the five
relabellings); at the frame of the fifth powers, `(x^5, y^5, z^5)`, it is a theorem (`Q6Frame5`: the frame `lv5`, with
`Q6Levels5`), so each theorem of the kernel holds at that frame by one application, and at the frame of its fifth
powers by two. The copies, the three twists and `a -> a^5`, each a relation beside `R` with its
push-forward, its pull-back and its saturation, are no rules here: at a closed tie the push-forward along one is the tie
read at a frame. A premise carried along `a -> a^5` is no theorem of these rules, and the files that carry one write the
copies after the law, as an extension (`native/`).
'''

DOC_TAIL = '''
At the Q6 side, what follows is in `Q6` and the files over it: closed ties, each saying that its pair holds at every
`R` that holds the rules it names, and no more. What reads a tie as a premise and concludes something else about the
words (a count kept, a separation, an invariant, a cancellation, the cut) is elimination: it needs the least such
relation, and the kernel names none. Those statements are the bridge's, on a least relation the bridge names
(`bridge/Least3`), and none is proved in the kernel's form. That at the frame of the letters it ties exactly the
words equal in `Q6`, the monoid of the cube clauses and the square, is one of them (`bridge/Q6Free`).

Under `prelude`: the word is the one inductive type, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.'''


def head(imports, doc):
    imp = ''.join(f'public import {m}\n' for m in imports)
    return f'module\n\nprelude\n{imp}\n/-!\n{doc}\n-/\n\npublic section\n\nnamespace Tristar3\n\n'


def prelude_text():
    o = []
    o.append('/-! ## The word -/\n\ninductive Word : Type\n  | A : Word\n  | B : Word\n  | C : Word\n'
             '  | tri : Word → Word → Word → Word\n')
    o.append('/-! ## The law\n\nThe frame `(x, y, z)`, the relation `R`' + (", the twists' relations" if PHIS else '')
             + ' and the law\'s rules, each a hypothesis over them.\nEvery other file of the kernel writes this block again, '
             'byte for byte, and each of its theorems names, by `include`,\nthe rules its chain applies. -/\n')
    o.append('section\n' + law_block())
    kinds = []
    for (_, _, k) in LAW:
        if k not in kinds:
            kinds.append(k)
    items = []
    for k in kinds:
        words = (f'* {GROUPS[k]}: ' + ', '.join(f'`{n}`' for (n, _, kk) in LAW if kk == k) + '.').split(' ')
        line = ''
        for w in words:   # each item wrapped at 120 columns, its next lines indented by two
            if line and len(line) + 1 + len(w) > 120:
                items.append(line + '\n')
                line = '  ' + w
            else:
                line = f'{line} {w}' if line else w
        items.append(line + '\n')
    o.append('/-! The rules, by kind:\n\n' + ''.join(items) + '-/\nend\n')
    return o, []


# ---- the data: words and proofs, written only through the grammar
def word(j, vs, hole=False):
    """a word of the data; `_`, a word Lean fills in from the step, only inside a proof"""
    if isinstance(j, str):
        if j in L3 or (hole and j == '_') or j in vs:
            return j
        raise Unwritable(f'the leaf {j!r} is neither a letter nor a variable of the entry')
    if isinstance(j, list) and len(j) == 4 and j[0] == 'tri':
        return f'(Word.tri {word(j[1], vs, hole)} {word(j[2], vs, hole)} {word(j[3], vs, hole)})'
    raise Unwritable(f'{j!r} is not a word')


def ident(v, what):
    if not isinstance(v, str) or not NAME.match(v) or v in RESERVED:
        raise Unwritable(f'{v!r} cannot be {what}')
    return v


def keys(d, need, may=()):
    """an object of the data holds the keys of its form and no other"""
    if not isinstance(d, dict) or not set(need) <= set(d) or not set(d) <= set(need) | set(may):
        raise Unwritable(f'{d!r} is not of the form {sorted(need)}' + (f' with {sorted(may)} optional' if may else ''))


class Scope:
    def __init__(self):
        self.thms = {}     # name -> the number of its word arguments
        self.uses = {}     # name -> the rules its chain applies, which its statement names
        self.stmt = {}     # name -> its variables, its premises and its conclusion, as the data writes them
        self.prem = 0      # the premises of the entry being written
        self.frames = {}   # name -> the frame's three letters (words) and the image of each rule (a theorem's name)

    def sig(self, h):
        if h in HORN:
            return HORN[h][1]
        if h in PRIMS:
            return PRIMS[h]
        if h in RULES:
            return ('w',) * RULES[h]
        if h in NEST:
            return ('w',) * NEST[h]
        if h in READ:
            return READ[h]
        if h in self.thms:
            return ('P',) * len(self.stmt[h][1]) if self.stmt[h][1] else ('w',) * self.thms[h]
        raise Unwritable(f'{h!r} is no rule of the law, no derived rule and no theorem written before it')


def inline(j, sc, vs, uses):
    """a proof; `uses` gathers the rules it applies, through the derived rules and the theorems it cites"""
    if not isinstance(j, list) or not j or not isinstance(j[0], str) or j[0] == 'tri':
        raise Unwritable(f'{j!r} is not a proof')
    if j[0] == 'at':
        return at(j, sc, vs, uses)
    if j[0] == 'premise':
        if len(j) != 2 or not isinstance(j[1], int) or isinstance(j[1], bool) or not 1 <= j[1] <= sc.prem:
            raise Unwritable(f'{j!r}: the entry has no such premise')
        return f'h{j[1]}'
    s = sc.sig(j[0])
    if len(j) - 1 != len(s):
        raise Unwritable(f'{j[0]} takes {len(s)} arguments, not {len(j) - 1}')
    args = []
    for k, a in zip(s, j[1:]):
        args.append(word(a, vs, True) if k == 'w' else f'({inline(a, sc, vs, uses)})')
    if j[0] in HORN or j[0] in sc.uses:
        u = HORN[j[0]][2] if j[0] in HORN else sc.uses[j[0]]
        uses |= u
        return ' '.join([applied(j[0], u)] + args)
    uses.add(j[0])
    return ' '.join([j[0]] + args)


def leaves(j):
    return {j} if isinstance(j, str) else set().union(*(leaves(a) for a in j[1:]))


def at(j, sc, vs, uses):
    """`["at", frame, theorem, word...]`: a theorem written before, read at a frame. Its letters are the frame's words,
    each passed by name; each rule it names is passed as the closed tie the frame lists as that rule's image (the
    relation's own rules name no letter and are passed as they are), so the citation applies those ties and nothing
    else, and its rules are theirs"""
    if len(j) < 3 or not isinstance(j[1], str) or j[1] not in sc.frames:
        raise Unwritable(f'{j[1:2]!r} is no frame declared before')
    letters, images = sc.frames[j[1]]
    n = j[2]
    if not isinstance(n, str) or n not in sc.stmt:
        raise Unwritable(f'{n!r} is no theorem written before, so it cannot be read at a frame')
    s = sc.sig(n)
    if len(j) - 3 != len(s):
        raise Unwritable(f'{n} takes {len(s)} arguments, not {len(j) - 3}')
    u = sorted(sc.uses[n], key=RANK.__getitem__)
    named = tleaves(sc.stmt[n]) | set().union(set(), *(tleaves(TIES[h]) for h in u if h in TIES))
    out = [n] + [f'({c} := {word(w, [])})' for c, w in zip(L3, letters) if c in named]
    for h in u:
        if h not in TIES:
            uses.add(h)
            out.append(h)
        elif h not in FRAMED:
            raise Unwritable(f'{n} applies {h}, a rule of a twist at a letter: its image at a frame would be a tie of '
                             f'the twist, which no theorem concludes, so {n} cannot be read at a frame')
        elif images[h] in FRAMED:   # a relabelling of the frame: the image of a rule is a rule of the law
            uses.add(images[h])
            out.append(images[h])
        else:
            img = images[h]
            uses |= sc.uses[img]
            out.append(f'({applied(img, sc.uses[img])})')
    return ' '.join(out + [word(a, vs, True) if k == 'w' else f'({inline(a, sc, vs, uses)})' for k, a in zip(s, j[3:])])


def frame(e, sc):
    """a frame: the words its letters `x`, `y`, `z` are read as, and for every rule of the law that names a letter the
    theorem written before that is its image, the rule with each letter replaced by its word (checked here): a closed
    tie, or for a rule with a premise a derived rule from that premise read so; no map on words is written, so the frame
    reads no word but its three"""
    keys(e, ('frame', 'letters', 'images'))
    name = ident(e['frame'], "a frame's name")
    if name in sc.thms or name in sc.frames or name in RANK or name in HORN or name in PRIMS:
        raise Unwritable(f'{name!r} cannot be a frame\'s name here')
    letters, images = e['letters'], e['images']
    if not isinstance(letters, list) or len(letters) != 3:
        raise Unwritable(f'{letters!r} is not the three words of a frame')
    for w in letters:
        word(w, [])
    if not isinstance(images, dict):
        raise Unwritable(f'{images!r} is not the images of the rules')
    sub = dict(zip(L3, letters))
    def image(w):
        return sub.get(w, w) if isinstance(w, str) else ['tri'] + [image(a) for a in w[1:]]
    for h in FRAMED:
        if h not in images:
            raise Unwritable(f'the frame {name} lists no image of the rule {h}')
    for h, n in images.items():
        if h not in FRAMED:
            raise Unwritable(f'{h!r} is no rule of the law that names a letter, so it has no image at a frame'
                             if h not in TIES else f'{h} is a rule of a twist: its image at a frame would be a tie of '
                             f'the twist, which no theorem concludes, so it has none')
        if not isinstance(n, str) or (n not in sc.stmt and n not in FRAMED):
            raise Unwritable(f'{n!r}, the image of {h} at the frame {name}, is no theorem written before and no rule '
                             f'of the law')
        rv, rp, rc = TIES[h]
        tv, tp, tc = sc.stmt[n] if n in sc.stmt else TIES[n]
        ren = dict(zip(tv, rv))
        back = lambda w: ren.get(w, w) if isinstance(w, str) else ['tri'] + [back(a) for a in w[1:]]
        if (len(tv) != len(rv) or len(tp) != len(rp)
                or any((back(a), back(b)) != (image(c), image(d)) for (a, b), (c, d) in zip(tp + [tc], rp + [rc]))):
            raise Unwritable(f'{n} is not the image of {h} at the frame {name}')
    sc.frames[name] = (letters, images)
    pic = ', '.join(f'`{c}` as `{show(w)}`' for c, w in zip(L3, letters))
    what = ('a rule of the law: the frame relabels the letters, and takes each rule of `R` that names a letter to a rule'
            if all(images[h] in FRAMED for h in FRAMED) else
            'a closed tie written before' if all(not TIES[h][1] for h in FRAMED) else
            'a theorem written before, a closed tie or, for a rule with a premise, a derived rule from that premise')
    text = (f'/-! ## The frame `{name}`: {pic}. The image of each rule, {what}: '
            + ', '.join(f'`{h}` is `{images[h]}`' for h in FRAMED) + ' -/')
    held = re.sub(r'`[^`]*`', lambda m: m.group(0).replace(' ', '\0'), text)
    return '\n'.join(l.replace('\0', ' ') for l in textwrap.wrap(held, 120, break_long_words=False,
                                                                break_on_hyphens=False)) + '\n'


def show(w):
    return w if isinstance(w, str) else '[' + ' '.join(show(a) for a in w[1:]) + ']'


def body(j, sc, vs, uses):
    """the proof at the top: a chain `tie_trans A (tie_trans B (...))` one step a line, as the chains are read"""
    if isinstance(j, list) and j and j[0] == 'tie_trans' and len(j) == 3:
        uses |= HORN['tie_trans'][2]
        return (f'{applied("tie_trans", HORN["tie_trans"][2])} ({inline(j[1], sc, vs, uses)})\n'
                f'    ({body(j[2], sc, vs, uses)})')
    return inline(j, sc, vs, uses)


def doc(t):
    if not isinstance(t, str):
        raise Unwritable(f'{t!r} is not a text')
    if '-/' in t or '/-' in t:
        raise Unwritable('a doc holds a comment marker')
    return t


def entry(e, sc):
    keys(e, ('name', 'lhs', 'rhs', 'proof'), ('doc', 'vars', 'premises'))
    name = ident(e['name'], "a theorem's name")
    if (name in sc.thms or name in HORN or name in RULES or name in PRIMS or name in NEST or name in READ
            or name in sc.frames):
        raise Unwritable(f'{name!r} cannot be a theorem\'s name here')
    vs = e.get('vars', [])
    if not isinstance(vs, list):
        raise Unwritable(f'{vs!r} is not a list of variables')
    for v in vs:
        ident(v, 'a variable')
        if v in RANK or v in HORN or v in sc.thms:
            raise Unwritable(f'{v!r} cannot be a variable: it names a rule, a derived rule or a theorem')
    if len(set(vs)) != len(vs):
        raise Unwritable('a variable declared twice')
    ps = e.get('premises', [])   # a derived rule: its premises, each a tie of `R`, and its proof a chain from them
    if (not isinstance(ps, list) or 'premises' in e and not ps
            or any(not isinstance(q, list) or len(q) != 2 for q in ps)):
        raise Unwritable(f'{ps!r} is not a list of premises, each a tie: two words')
    pre = ''.join(f'\n    (h{k} : R {word(a, vs)} {word(b, vs)})' for k, (a, b) in enumerate(ps, 1))
    if ps and any(v not in set().union(*(leaves(a) | leaves(b) for a, b in ps)) or re.fullmatch(r'h[0-9]+', v)
                  for v in vs):
        raise Unwritable(f'a variable of {name} is in no premise, or is named as a premise is')
    binder = (f' {{{" ".join(vs)} : Word}}' if ps else f' ({" ".join(vs)} : Word)') if vs else ''
    d = f'/-- {doc(e["doc"]).strip(" ")} -/\n' if e.get('doc') is not None else ''
    uses = set()
    sc.prem = len(ps)
    proof = body(e['proof'], sc, vs, uses)
    sc.prem = 0
    text = (f'{include(uses)}{d}theorem {name}{binder}{pre} :\n    R {word(e["lhs"], vs)}\n'
            f'      {word(e["rhs"], vs)} :=\n  {proof}\n')
    sc.thms[name] = len(vs)
    sc.uses[name] = uses
    sc.stmt[name] = (vs, [tuple(q) for q in ps], (e['lhs'], e['rhs']))
    return text


def module_text(d, sc):
    keys(d, ('module', 'imports', 'doc', 'entries'))
    ident(d['module'], 'a module')
    if not isinstance(d['imports'], list) or not isinstance(d['entries'], list):
        raise Unwritable(f'the imports and the entries of {d["module"]} are not lists')
    for m in d['imports']:
        if m not in sc.modules:
            raise Unwritable(f'{m!r} is no module of the kernel written before {d["module"]}')
    o, names = [], []
    o.append('section\n' + law_block())
    for e in d['entries']:
        if isinstance(e, dict) and 'section' in e:
            keys(e, ('section',))
            o.append(f'/-! ## {doc(e["section"])} -/\n')
        elif isinstance(e, dict) and 'frame' in e:
            o.append(frame(e, sc))
        elif isinstance(e, dict) and 'item' in e:   # an item's label and title, the article's: no Lean is written
            keys(e, ('item',), ('title',))
        elif isinstance(e, dict) and 'horn' in e:
            keys(e, ('horn',))
            if not isinstance(e['horn'], str) or e['horn'] not in HORN or e['horn'] in sc.thms:
                raise Unwritable(f'{e["horn"]!r} is no derived rule, or is written twice')
            o.append(include(HORN[e['horn']][2]) + HORN[e['horn']][0])
            sc.thms[e['horn']] = -1
            names.append(e['horn'])
        else:
            o.append(entry(e, sc))
            names.append(e['name'])
    o.append('end\n')
    return head(d['imports'], doc(d['doc'])) + '\n'.join(o) + '\nend Tristar3\n\n' + ''.join(
        f'#print axioms Tristar3.{n}\n' for n in names)


KERNEL = 'kernel.tpp'   # the tree's law, and the modules of the kernel after the prelude in the order they are written
LAKE = os.path.join(HERE, 'lakefile.toml')
ROOTS = re.compile(r'(\[\[lean_lib\]\]\nname = "Ternary"\nsrcDir = "ternary"\nroots = )(\[[^\]\n]*\])\n')


def sources(name):
    """the sources of modules/ the kernel is written from at the law `name`: each module after the prelude in the order
    modules/kernel.tpp gives, and its file, the law's own where it has one"""
    side = (name.split('-') + ['q6'])[1]
    order = tpp.load_kernel(os.path.join(DATA, KERNEL), f'modules/{KERNEL}')[1] if side == 'q6' else []
    return [(m, f'{m}/{m}.{name}.tpp' if os.path.isfile(os.path.join(DATA, m, f'{m}.{name}.tpp')) else f'{m}/{m}.tpp')
            for m in order]


def texts(name):
    """the files of the kernel at the law `name`"""
    select(name)
    sc = Scope()
    sc.modules = {'Prelude3'}
    o, names = prelude_text()
    demand, side = (name.split('-') + ['q6'])[:2]
    out = {'Prelude3': head([], DOC_HEAD + DOC_SIDE[side] + DOC_LAW[demand]
                               + (DOC_SELFSIM if (demand, side) == ('pull', 'q6') else '') + DOC_TAIL) + '\n'.join(o)
           + '\nend Tristar3\n\n' + ''.join(f'#print axioms Tristar3.{n}\n' for n in names)}
    for m, f in sources(name):
        if not NAME.match(m) or m in sc.modules:
            raise Unwritable(f'{m!r} cannot be a module here')
        d = tpp.load(os.path.join(DATA, f), f'modules/{f}')
        if d.get('module') != m:
            raise Unwritable(f'modules/{f} names another module')
        out[m] = module_text(d, sc)
        sc.modules.add(m)
    return out


def tree_law():
    """the law the tree is built at: the line `law NAME` of modules/kernel.tpp"""
    name = tpp.load_kernel(os.path.join(DATA, KERNEL), f'modules/{KERNEL}')[0]
    if name not in LAWS:
        raise Unwritable(f'{name!r} is no law of the emitter')
    return name


def alt(top):
    """every other law's kernel, written into top/<law>/, and its modules in order, one law a line"""
    name = tree_law()
    for other in LAWS:
        if other == name:
            continue
        out = texts(other)
        os.makedirs(os.path.join(top, other), exist_ok=True)
        for m, t in out.items():
            open(os.path.join(top, other, m + '.lean'), 'w').write(t)
        print(other, ' '.join(out))


def main():
    a = sys.argv[1:]
    try:
        for n in LAWS:   # every law's rules read as Horn clauses of `R` first: a rule of another form stops the run
            select(n)
        if '--alt' in a:   # the other laws, for check.sh to build: nothing of the tree is read or written
            alt(a[a.index('--alt') + 1])
            sys.exit(0)
        if '--rules' in a:   # the tree's law, for check.sh to compare with the bridge's `Least`: nothing is written
            print(''.join(f'{h}\n' for (_, h, _) in law(tree_law())), end='')
            sys.exit(0)
        if '--order' in a:   # the modules of the kernel after the prelude, in order, for check.sh: nothing is written
            print(' '.join(tpp.load_kernel(os.path.join(DATA, KERNEL), f'modules/{KERNEL}')[1]))
            sys.exit(0)
        out = texts(tree_law())
    except (Unwritable, tpp.TppError) as e:
        print(f'FAIL emit: {e}')
        sys.exit(1)
    except (OSError, ValueError) as e:   # a file of modules/ missing, or not text
        print(f'FAIL emit: modules/ cannot be read: {e}')
        sys.exit(1)
    check = '--check' in sys.argv[1:]
    bad = 0
    have = set(os.listdir(OUT))
    for m, t in out.items():
        p = os.path.join(OUT, m + '.lean')
        if check:
            same = os.path.isfile(p) and open(p, 'rb').read() == t.encode()
            if not same:
                bad = 1
                print(f'FAIL emit ternary/{m}: the committed file is not what emit.py writes')
        else:
            open(p, 'w').write(t)
    for f in sorted(have - {m + '.lean' for m in out}):
        bad = 1
        print(f'FAIL emit ternary/{f}: a file of ternary/ that emit.py does not write')
    # the kernel's library in lakefile.toml: its roots are the files written here, in their order
    roots = '[' + ', '.join(f'"{m}"' for m in out) + ']'
    lake = open(LAKE).read()
    hits = ROOTS.findall(lake)
    if len(hits) != 1:
        bad = 1
        print('FAIL emit lakefile.toml: no one library Ternary on ternary/ with its roots on one line')
    elif check and hits[0][1] != roots:
        bad = 1
        print('FAIL emit lakefile.toml: the roots of Ternary are not the files emit.py writes')
    elif not check:
        open(LAKE, 'w').write(ROOTS.sub(lambda m: m.group(1) + roots + '\n', lake))
    if check and not bad:
        n = sum(t.count('\n#print axioms ') + t.startswith('#print axioms ') for t in out.values())
        print(f'emitted  ternary/: {len(out)} files, {n} theorems, each file byte for byte what emit.py writes')
    if check:   # the LaTeX form of every source of every law: read back, it is the source's data
        fs = sorted({f for n in LAWS for _, f in sources(n)})
        for f in fs:
            d = tpp.load(os.path.join(DATA, f), f'modules/{f}')
            try:
                same = tpp.loads_tex(tpp.tex(d), f'modules/{f} (LaTeX)') == d
            except tpp.TppError as e:
                same = False
                print(f'FAIL latex {e}')
            if not same:
                bad = 1
                print(f'FAIL latex modules/{f}: its LaTeX form reads back as other data')
        if not bad:
            print(f'latex    modules/: {len(fs)} sources, each read back from its LaTeX form as the same data')
    sys.exit(bad)


if __name__ == '__main__':
    main()
