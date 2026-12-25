"""Writes `NativeEmerge.lean`, run by `gen_port.py`: the law's self-similarity as theorems, with no rule of a copy.
`gen_port.py` sets `KERNEL` to the kernel's `ternary/` folder.

Part 1 states each of the eighteen rules of the law that name the frame at the frame of the fifth powers, in this
file's own words, and proves it by the kernel's theorem that carries it (`Q6Levels5`, `Q6Frame5`), applied at the rules
that theorem includes (read off its `include` line). Lean so checks that those theorems are the rules, at bare words.
The three rules of the tie name no frame.

Part 2 proves the same eighteen at the frame of the twenty-fifth powers. No chain is written: each is its theorem of
part 1 with the frame set to the fifth powers and the rules set to the theorems of part 1.

Part 3 reads `law5_F_yx` at the twisted frame `(x, z, y)`, whose 21 rules are the 21 rules.

Nothing is searched; Lean checks every term, and this script proves nothing. The block's hypotheses are the 21 rules
alone. The kernel's includes are read here rather than written by hand."""
import os
import re

L = 'xyz'
OTHER = {('x', 'y'): 'z', ('x', 'z'): 'y', ('y', 'x'): 'z', ('y', 'z'): 'x', ('z', 'x'): 'y', ('z', 'y'): 'x'}


def T(u, c, v):
    return '(Word.tri %s %s %s)' % (u, c, v)


def five(a):
    return T(a, a, T(a, a, a))


def rules(fr):
    """the eighteen rules that name the frame, at the frame fr (a letter's word): name -> (binders, statement)"""
    out = {}
    for a in L:
        A = fr[a]
        out['N12_' + a] = ('(a b d e : Word)', 'R %s %s' % (T(T('a', 'b', A), 'd', 'e'), T('a', T('b', A, 'd'), 'e')))
        out['N23_' + a] = ('(a b d e : Word)', 'R %s %s' % (T('a', T('b', A, 'd'), 'e'), T('a', 'b', T(A, 'd', 'e'))))
    for a in L:
        for b in L:
            if b != a:
                A, B, C = fr[a], fr[b], fr[OTHER[(a, b)]]
                out['F_%s%s' % (b, a)] = ('(w : Word)', 'R %s %s' % (T(B, A, T(A, A, 'w')), T(A, A, T(A, C, 'w'))))
    for a in L:
        A = fr[a]
        out['pbF_' + a] = ('{u v : Word} (h : R %s %s)' % (T(A, A, 'u'), T(A, A, 'v')), 'R u v')
        out['pbB_' + a] = ('{u v : Word} (h : R %s %s)' % (T('u', A, A), T('v', A, A)), 'R u v')
    return out


def hyp(name, binders, stmt):
    b = binders.replace(' (h : ', '§').split('§')
    if len(b) == 2:
        return '(tie_%s : ∀ %s, %s → %s)' % (name, b[0], b[1][:-1], stmt)
    return '(tie_%s : ∀ %s, %s)' % (name, binders, stmt)


BASE = {a: a for a in L}
F5 = {a: five(a) for a in L}
F25 = {a: T(F5[a], F5[a], T(F5[a], F5[a], F5[a])) for a in L}
TIE = ['(tie_refl : ∀ (w : Word), R w w)',
       '(tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)',
       "(tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))"]
base = rules(BASE)
ORDER = ['N12_x', 'N12_y', 'N12_z', 'N23_x', 'N23_y', 'N23_z', 'F_yx', 'F_zx', 'F_xy', 'F_zy', 'F_xz', 'F_yz',
         'pbF_x', 'pbF_y', 'pbF_z', 'pbB_x', 'pbB_y', 'pbB_z']
HYPNAME = {n: 'tie_' + (n if not n.startswith('F_') else 'F_%s%s%s%s' % (n[2], n[3], n[3], n[3])) for n in ORDER}
ALL = ['tie_refl', 'tie_meet', 'tie_cong'] + [HYPNAME[n] for n in ORDER]

# the kernel's theorem for each rule at the fifth powers, and the rules it includes, read off its `include` line
INCLUDES = {}
for f in sorted(os.listdir(KERNEL)):
    if f.endswith('.lean'):
        for m in re.finditer(r"^include ([^\n]*) in\n(?:/--(?:.|\n)*?-/\n)?theorem ([\w']+)",
                             open(os.path.join(KERNEL, f), encoding='utf-8').read(), re.M):
            INCLUDES[m.group(2)] = m.group(1).split()
KTHM = {}
for a in L:
    KTHM['N12_' + a] = ('nest12_%s5' % a, 'a b d e')
    KTHM['N23_' + a] = ('nest23_%s5' % a, 'a b d e')
    KTHM['pbF_' + a] = ('pbF5_' + a, 'h')
    KTHM['pbB_' + a] = ('pbB5_' + a, 'h')
    for b in L:
        if b != a:
            KTHM['F_%s%s' % (b, a)] = ('lv5F_%s%s' % (b, a), 'w')
KERNEL_OF = {n: (kn, INCLUDES[kn], args) for n, (kn, args) in KTHM.items()}

out = ['''module

prelude
public import Q6Frame5

/-!
# The law at the level of the fifth powers, from the law, with no rule of a copy

The block below holds the 21 rules of the law at a frame of three words, and no relation of a copy: the law's
self-similarity, read off the law by instantiation.

**Part 1.** Each of the eighteen rules that name the frame is stated here at the frame `(x^5, y^5, z^5)`, with
`a^5 = [a a [a a a]]`, at bare words, and is a theorem of the 21 rules at `(x, y, z)`: the kernel's own chain carries
it (`lv5F_*`, `nest12_*5`, `nest23_*5`, `pbF5_*`, `pbB5_*`). The three rules of the tie name no frame. So the law at
the level is a theorem of the law (`law5_*`), and every theorem of the kernel holds at the level by one application.

**Part 2.** The same eighteen at the frame `(x^25, y^25, z^25)` (`law25_*`). No chain is written: each is its theorem
of part 1 with the frame set to the fifth powers and each rule set to its theorem of part 1. The step applies to its
own output. A pull-back is a statement with a premise, and it is carried like the others.

**Part 3.** The twist of a theorem is the theorem at the twisted frame: the 21 rules at `(x, z, y)` are the 21 rules,
so `law5_F_yx` read there is `law5_F_zx` (`twist_law5_F_yx`), with no rule of a twist.

What is not read off the law: a premise carried along `a -> a^5` (from `R u v`, the tie of the copies of `u` and `v`).
No theorem here or in the kernel states it.

Written by `gen_emerge.py`.
Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom, no tactic.
-/

public section

namespace Tristar3.Emerge

section
variable {x y z : Word} {R : Word → Word → Prop}
  ''' + '\n  '.join(TIE + [hyp(HYPNAME[n][4:], *base[n]) for n in ORDER]) + '\n']

at5 = rules(F5)
for n in ORDER:
    kn, inc, args = KERNEL_OF[n]
    out.append('include %s in' % ' '.join(inc))
    out.append('/-- the rule `%s` at the frame of the fifth powers: the kernel\'s `%s` -/' % (HYPNAME[n], kn))
    out.append('theorem law5_%s %s :\n    %s :=\n  Tristar3.%s %s %s\n' % (n, at5[n][0], at5[n][1], kn, ' '.join(inc), args))

at25 = rules(F25)
for n in ORDER:
    kn, inc, args = KERNEL_OF[n]
    need = set()                                          # the base rules the level-5 arguments name
    terms = []
    for h in inc:
        if h in ('tie_refl', 'tie_meet', 'tie_cong'):
            terms.append('(%s := %s)' % (h, h))
            need.add(h)
        else:
            m = [k for k in ORDER if HYPNAME[k] == h][0]
            terms.append('(%s := law5_%s %s)' % (h, m, ' '.join(KERNEL_OF[m][1])))
            need |= set(KERNEL_OF[m][1])
    used = [h for h in ALL if h in need]
    out.append('include %s in' % ' '.join(used))
    out.append('/-- the rule `%s` at the frame of the twenty-fifth powers: `law5_%s` at the frame of the fifth powers, '
               'its rules the theorems above -/' % (HYPNAME[n], n))
    frame = ' '.join('(%s := %s)' % (a, F5[a]) for a in L if n.startswith('F_') or n.endswith('_' + a))
    out.append('theorem law25_%s %s :\n    %s :=\n  law5_%s %s\n    %s %s\n'
               % (n, at25[n][0], at25[n][1], n, frame, '\n    '.join(terms), args))

# Part 3: the twist of a theorem is the theorem at the twisted frame, since the 21 rules at (x, z, y) are the 21 rules
SW = {'x': 'x', 'y': 'z', 'z': 'y'}


def swap_name(h):
    if h in ('tie_refl', 'tie_meet', 'tie_cong'):
        return h
    head, tail = h.rsplit('_', 1)
    return head + '_' + ''.join(SW[c] for c in tail)


kn, inc, args = KERNEL_OF['F_yx']
out.append('include %s in' % ' '.join(h for h in ALL if h in {swap_name(k) for k in inc}))
out.append('/-- the twist at `x` of `law5_F_yx` is `law5_F_yx` at the frame `(x, z, y)`: its statement there is the '
           'statement of `law5_F_zx`, and each rule it names there is a rule of the block -/')
out.append('theorem twist_law5_F_yx %s :\n    %s :=\n  law5_F_yx (x := x) (y := z) (z := y)\n    %s %s\n'
           % (at5['F_zx'][0], at5['F_zx'][1], '\n    '.join('(%s := %s)' % (h, swap_name(h)) for h in inc), args))
out.append('end\n\nend Tristar3.Emerge\n')
names = ['law5_' + n for n in ORDER] + ['law25_' + n for n in ORDER] + ['twist_law5_F_yx']
# the module's text, and its theorems for the axiom check (`gen_port.py`)
TEXT = '\n'.join(out)
NAMES = ['Tristar3.Emerge.' + n for n in names]
