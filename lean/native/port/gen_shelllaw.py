"""Writes `NativeShellLaw.lean`, run by `gen_port.py`: the shell law's rules as theorems of the cube shell tie.
`gen_port.py` sets `KERNEL` to the kernel's `ternary/` folder and `NATIVE` to this folder.

The block is the cube shell tie as `NativeCubeShell.lean` writes it (read from that file's section `Shell`): six loads,
four TriStars, each TriStar's six clauses in front of every word, the nesting and the pull-backs at every load. A
TriStar `{p, q, r}` holds, at the frame `(p, q, r)`, the kernel's 21 rules: its clauses are the cube clauses at that
frame, and so are its nesting and its pull-backs. So a theorem of the kernel read at that frame is one application,
its letters passed as the three loads and each rule it names as that rule's name at the frame. Part 1 reads the kernel's
clauses behind (`tie_B_*`) and the sixth-power tie in front and behind (`tie_SF_*`, `tie_SB_*`) at each ordered pair of
one TriStar. Part 2 states the sixth-power tie at each ordered far pair (two loads that share no TriStar), through each
crossing load `k`, which shares a TriStar with each: one meet of two theorems of part 1, at every `k`, none chosen.

The rules' images are read off the kernel's own `include` lines (`ternary/Q6.lean`), and each is passed by name. Nothing
is searched, and this script proves nothing: Lean checks every term."""
import os
import re

LOADS = 'abcdef'
q6 = open(os.path.join(KERNEL, 'Q6.lean'), encoding='utf-8').read()
INCLUDES = {m.group(2): m.group(1).split()
            for m in re.finditer(r"^include ([^\n]*) in\n(?:/--(?:.|\n)*?-/\n)?theorem ([\w']+)", q6, flags=re.M)}
shell = open(os.path.join(NATIVE, 'NativeCubeShell.lean'), encoding='utf-8').read()
BLOCK = re.search(r'namespace Shell\n\nsection\n(variable \{a b c d e f : Word\} \{R : Word → Word → Prop\}\n(?:  .*\n)+)',
                  shell).group(1)
ORDER = re.findall(r'^  \((tie_\w+) :', BLOCK, flags=re.M)

# the TriStars, read off the clauses: `tie_F_<m><lll>` ties `m l (l l w)` to `l l (l t w)`, `t` the third load
TRI = {}
for m in re.finditer(r'\(tie_F_(\w)(\w)\2\2 : ∀ \(w : Word\), R \((?:Word\.)?tri \1 \2 \((?:Word\.)?tri \2 \2 w\)\) '
                     r'\((?:Word\.)?tri \2 \2 \((?:Word\.)?tri \2 (\w) w\)\)\)', BLOCK):
    q, p, r = m.groups()
    TRI[(p, q)] = r
assert len(TRI) == 24 and all(TRI[(p, TRI[(p, q)])] == q and TRI[(q, p)] == r for (p, q), r in TRI.items())
FAR = [(p, q) for p in LOADS for q in LOADS if p != q and (p, q) not in TRI]
assert len(FAR) == 6


def T(u, c, v):
    return '(Word.tri %s %s %s)' % (u, c, v)


def image(h, s):
    """the name of the kernel's rule `h` at the frame `s` (a letter of the kernel to a load)"""
    if h in ('tie_refl', 'tie_meet', 'tie_cong'):
        return h
    head, tail = h.rsplit('_', 1)
    return head + '_' + ''.join(s[c] for c in tail)


def at(kname, s, arg):
    """the kernel's theorem `kname` at the frame `s`, each rule passed by name: (its rules in the block, its term)"""
    inc = INCLUDES[kname]
    used = [image(h, s) for h in inc]
    assert all(u in ORDER for u in used), (kname, used)
    term = 'Tristar3.%s %s\n    %s %s' % (kname, ' '.join('(%s := %s)' % (c, s[c]) for c in 'xyz'),
                                         ' '.join('(%s := %s)' % (h, image(h, s)) for h in inc), arg)
    return set(used), term


def six(p, W='W'):
    return T(p, p, T(p, p, T(p, p, W)))


def bsix(p, W='W'):
    return T(T(T(W, p, p), p, p), p, p)


out, names, rules = [], [], {}


def thm(name, used, doc, binders, stmt, term):
    rules[name] = used
    names.append(name)
    out.append('include %s in' % ' '.join(h for h in ORDER if h in used))
    out.append('/-- %s -/' % doc)
    out.append('theorem %s %s :\n    %s :=\n  %s\n' % (name, binders, stmt, term))


def applied(name, arg):
    return '%s %s %s' % (name, ' '.join(h for h in ORDER if h in rules[name]), arg)


out.append('/-! ## Part 1: at each ordered pair of one TriStar, the kernel read at the TriStar\'s frame -/\n')
for (p, q), r in sorted(TRI.items()):
    s = {'x': p, 'y': q, 'z': r}
    used, term = at('tie_B_yxxx', s, 'w')
    thm('shell_B_%s%s' % (q, p * 3), used,
        'the clause `%s.%s ~ %s.%s` behind every word: the kernel\'s `tie_B_yxxx` at the frame `(%s, %s, %s)`'
        % (q, p * 3, p * 3, r, p, q, r),
        '(w : Word)', 'R %s\n      %s' % (T(T('w', q, p), p, p), T(T('w', p, p), p, r)), term)
for (p, q), r in sorted(TRI.items()):
    s = {'x': p, 'y': q, 'z': r}
    used, term = at('tie_SF_x_y', s, 'W')
    thm('shell_SF_%s_%s' % (p, q), used,
        'the sixth-power tie `%s^6 ~ %s^6` in front of every word: the kernel\'s `tie_SF_x_y` at the frame `(%s, %s, %s)`'
        % (p, q, p, q, r), '(W : Word)', 'R %s\n      %s' % (six(p), six(q)), term)
    used, term = at('tie_SB_x_y', s, 'W')
    thm('shell_SB_%s_%s' % (p, q), used,
        'the sixth-power tie `%s^6 ~ %s^6` behind every word: the kernel\'s `tie_SB_x_y` at the frame `(%s, %s, %s)`'
        % (p, q, p, q, r), '(W : Word)', 'R %s\n      %s' % (bsix(p), bsix(q)), term)

out.append('/-! ## Part 2: at each ordered far pair, through each crossing load -/\n')
for (l, m) in FAR:
    for k in LOADS:
        if (k, l) in TRI and (k, m) in TRI:
            for side, st in (('SF', six), ('SB', bsix)):
                a, b = 'shell_%s_%s_%s' % (side, k, l), 'shell_%s_%s_%s' % (side, k, m)
                thm('shell_%s_%s_%s_%s' % (side, l, m, k), rules[a] | rules[b] | {'tie_meet'},
                    'the sixth-power tie `%s^6 ~ %s^6` %s every word, at the far pair `(%s, %s)`: the meet of `%s` and '
                    '`%s` through the crossing load `%s`' % (l, m, 'in front of' if side == 'SF' else 'behind', l, m, a, b, k),
                    '(W : Word)', 'R %s\n      %s' % (st(l), st(m)),
                    'tie_meet (%s) (%s)' % (applied(a, 'W'), applied(b, 'W')))

HEAD = '''module

prelude
public import Q6
public import NativeCubeShell

/-! "Shell" here: the law of the four TriStars of `NativeCubeShell` on six loads, written as tie premises. -/

/-!
# The shell law, carried: its rules are theorems of the cube shell tie

The shell law of four TriStars is written on the strings of the six loads by the cube clause
`m.lll ~ lll.tau_l(m)` at all 30 ordered pairs of loads, the six far clauses among them, and the sixth-power tie
`l^6 ~ m^6`. Read at words, a rule of it stands in front of every word and behind it. This file states, at the cube
shell tie of `NativeCubeShell` (the same block: no relation is defined, the six loads are any six words, and each
statement holds at every relation `R` that holds the rules it names), each rule of the shell law that is not a rule of
the block, so that each rule of the shell law is a rule or a theorem of the cube shell tie at the same relation:

| rule of the shell law | in front of every word | behind every word |
|---|---|---|
| the 24 clauses of the four TriStars | `tie_F_*`, the block's rules | `shell_B_*`, here (24) |
| the six far clauses | `bondF_*` of `NativeCubeShell` | `bondB_*` of `NativeCubeShell` |
| the sixth-power tie at the 24 ordered pairs of one TriStar | `shell_SF_<p>_<q>`, here (24) | `shell_SB_<p>_<q>`, here (24) |
| the sixth-power tie at the 6 ordered far pairs | `shell_SF_<l>_<m>_<k>`, here (24) | `shell_SB_<l>_<m>_<k>`, here (24) |

The TriStar with the loads `p`, `q`, `r`, its centre tying its legs, holds the kernel's 21 rules at the frame `(p, q, r)`: its
six clauses are the cube clauses at that frame, its nesting and its pull-backs the kernel's at its letters. So the clauses behind and the sixth-power tie at
a pair of one TriStar are the kernel's `tie_B_yxxx`, `tie_SF_x_y` and `tie_SB_x_y` read at the frame of that pair, one
application each. A far pair `(l, m)` shares no TriStar; each of the four other loads `k` crosses it and shares a
TriStar with each of `l` and `m`, and the meet of `k^6 ~ l^6` and `k^6 ~ m^6` gives `l^6 ~ m^6`, at every `k`.

So a tie of the shell law, at a written chain of its rules, is a tie of the cube shell tie: one direction of
their equivalence. The other direction, that the shell law holds the pull-backs along the doubled loads, is its
cancellation, a statement of its least relation, and is not stated here.

Written by `gen_shelllaw.py`.
Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom, no tactic.
-/

public section

namespace Tristar3.ShellLaw

section
'''
TEXT = HEAD + BLOCK + '\n' + '\n'.join(out) + 'end\n\nend Tristar3.ShellLaw\n'
NAMES = ['Tristar3.ShellLaw.' + n for n in names]
