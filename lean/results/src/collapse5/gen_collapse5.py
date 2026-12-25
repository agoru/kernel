"""The collapse of the six pairs of five letters that the closure search leaves: the classes of xyxyz ~ zyzyx and of
its reverse, written as rules over the lines (Lean letters: x, y, z are T, F, B).

  python3 -I gen_collapse5.py write OUT        write the modules into OUT, their order into OUT/collapse5.order,
                                               and print the table of the certificates

A class is one pair P ~ Q and two written words E, E2 of even length whose squares are one element of the group of
Q6 modulo the premise. Its derivation, each step a rule over the lines with each exchange at every word as a binder
(a quantified premise), which Lean checks:

  1. stage 1 (the eleven lines): from P ~ Q the tie [U F U] ~ [W F W], U = T^k E F^-1 and W = E2 F^-1 written
     positively, by a product of conjugates of the premise's relator and of its turn by T T T;
  2. the items (the eleven lines, with P ~ Q and U ~ W as premises): relators of E = <a, r> (a = T T, r = T T T F F F,
     the even part of the group of Q6 modulo the lap), each a product of conjugates of earlier ones, each written as a
     tie of two written words;
  3. the letters (the eleven lines, with P ~ Q and U ~ W as premises): T F^-1 as a product of conjugates of the last
     item, so T ~ F.

No line gives U ~ W from [U F U] ~ [W F W]: the letters are a collapse rule with U ~ W as a premise. The certificates
of 1, 2 and 3 are found by a beam search in E (`search.py`), checked in G0 (`q6grp.py`), and
translated step by step into derivations (`chains.py`, over the normal form of `../common/native.py`). Lean checks
every one: no term depends on the search. The table printed lists each certificate with the length of its strings; the
check compares it with collapse5.table. The generated modules take each exchange at every word; Collapse5.lean, by
hand, states stage 1 over the eleven lines as the prelude writes them (`Base6.exch_of`).
"""
import os
import re
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import q6grp as grp  # noqa: E402
import search  # noqa: E402
import chains  # noqa: E402
from chains import Pf, comb, t, LN, tri, trans  # noqa: E402

CLASSES = [('Collapse5C2', 'BFBFT', 'TFTFB', 'FFBBTTBBTF', 'TTTTFFTTFFTFFBBB'),
           ('Collapse5C6', 'BFTFT', 'TFBFB', 'FTBBTTBBFF', 'BBBFFTFFTTFFTTTT')]

LINES11 = '''variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (eBTF : ∀ w : Word, K (tri B T (tri T T w)) (tri T T (tri T F w)))
  (eFTB : ∀ w : Word, K (tri F T (tri T T w)) (tri T T (tri T B w)))
  (eTFB : ∀ w : Word, K (tri T F (tri F F w)) (tri F F (tri F B w)))
  (eBFT : ∀ w : Word, K (tri B F (tri F F w)) (tri F F (tri F T w)))
  (eTBF : ∀ w : Word, K (tri T B (tri B B w)) (tri B B (tri B F w)))
  (eFBT : ∀ w : Word, K (tri F B (tri B B w)) (tri B B (tri B T w)))
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))'''
SIG = 'variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}'

HEAD = '''module

prelude
%s
/-! %s Each exchange is taken at every word; the other lines as the prelude writes them. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Tristar3
namespace %s

section Lines
''' + SIG + '\n' + LINES11 + '''
include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest

'''


def module_text(ns, imports, doc, g, extra=''):
    body = '\n'.join(g.out)
    imp = ''.join('public import %s\n' % m for m in imports)
    text = HEAD % (imp, doc, ns) + body + '\nend Lines\n' + extra + '\nend %s\nend Tristar3\n' % ns
    names = re.findall(r'^theorem\s+(\S+)', text, re.M)
    ax = ''.join('#print axioms Tristar3.%s.%s\n' % (ns, n) for n in names)
    return text + '\n' + ax


def L(s): return list(s)


def pad_pair(P, Q):
    """two positive strings with one length modulo six: the laps behind to one odd length"""
    assert (len(P) - len(Q)) % 6 == 0
    n = max(len(P), len(Q))
    P = P + ['T'] * (n - len(P)); Q = Q + ['T'] * (n - len(Q))
    if n % 2 == 0:
        P = P + ['T']; Q = Q + ['T']
    return P, Q


def split_relator(rho):
    """a tie (P, Q) for a relator rho of E: rho rotated and cut, rho' = X Y = h rho h^-1, P = pos(X), Q = pos(Y^-1);
    the shortest of the cuts, the first in order"""
    best = None
    n = len(rho)
    for i in range(n):
        rot = rho[i:] + rho[:i]
        h = search.inv(rho[:i])
        for j in range(1, n + 1):
            X, Y = rot[:j], rot[j:]
            P = grp.pos(grp.e2g0(X)); Q = grp.pos(grp.e2g0(search.inv(Y)))
            if (len(P) - len(Q)) % 6: continue
            P2, Q2 = pad_pair(P, Q)
            if best is None or len(P2) < len(best[0]):
                best = (P2, Q2, h)
    P2, Q2, h = best
    assert grp.mul(grp.ev(P2), grp.inv(grp.ev(Q2))) == grp.e2g0(search.red(h + rho + search.inv(h)))
    return best


def klass(name, p, q, e, e2, outdir, row):
    """the modules of one class; `row` receives the lines of the table"""
    R0 = grp.g0_to_e(grp.mul(grp.ev(p), grp.inv(grp.ev(q))))
    tau = lambda w: [(x, ee if x == 'a' else (3 - ee) % 3) for x, ee in w]
    TR0 = search.red(tau(R0))
    X3 = grp.ev('TTT')
    assert grp.e2g0(TR0) == grp.mul(X3, grp.mul(grp.e2g0(R0), grp.inv(X3)))
    Ee = grp.g0_to_e(grp.ev(e)); E2e = grp.g0_to_e(grp.ev(e2))
    Jsq = search.red(Ee + Ee + search.inv(E2e + E2e))
    Jw = search.red(Ee + search.inv(E2e))
    assert (len(e) - len(e2)) % 6 == 0 and len(e) % 2 == 0 and e[-1] == 'F' and len(e2) >= len(e)
    U = ['T'] * (len(e2) - len(e)) + L(e[:-1])
    W = grp.pos(grp.mul(grp.ev(e2), grp.inv(grp.ev('F'))))
    assert len(W) <= len(U) and (len(U) - len(W)) % 6 == 0
    W = W + ['T'] * (len(U) - len(W))
    assert grp.mul(grp.ev(U), grp.inv(grp.ev(W))) == grp.e2g0(Jw)
    row('%s: %s ~ %s; [U F U] ~ [W F W] at U = %s, W = %s' % (name, p, q, ''.join(U), ''.join(W)))
    longest = []
    # stage 1
    c1 = search.reduce_to_empty(Jsq, [R0, TR0])
    assert c1 is not None, 'stage 1: no certificate'
    H01 = {0: (grp.ID, 0), 1: (X3, 0)}
    to_g0 = lambda cert: [(grp.mul(grp.e2g0(c), H01[i][0]), H01[i][1], s) for c, i, s in cert]
    us = U + ['F'] + U; vs = W + ['F'] + W
    assert grp.mul(grp.ev(us), grp.inv(grp.ev(vs))) == grp.e2g0(Jsq)
    mods = []
    ns0 = '%s.Stage1' % name
    g = chains.Gen(ns0)
    hp = Pf(comb(L(p)), comb(L(q)), 'h')
    pf, K = chains.cert_chain(g, us, vs, [hp], to_g0(c1))
    jl, jr = tri(comb(U), 'F', comb(U)), tri(comb(W), 'F', comb(W))
    pf = trans(g.rebr(jl, comb(us)), trans(pf, g.rebr(comb(vs), jr)))
    g.theorem('stage1', [('h', comb(L(p)), comb(L(q)))], pf)
    mods.append((ns0, g, [], 'Stage 1: from the premise, [U F U] ~ [W F W].', ''))
    n = len(us) + 6 * K; longest.append(n)
    row('  stage 1: %d conjugates of the premise and its turn, %d laps, strings of %d letters' % (len(c1), K, n))
    # the items
    items = search.items_search([R0, TR0, Jw], width=100, steps=14, maxlen=40, keep=24)
    assert len(items[-1][0]) == 1 and items[-1][0][0][0] == 'r'
    need = {len(items) - 1}; stack = [len(items) - 1]
    while stack:
        k = stack.pop()
        if items[k][1] is None: continue
        for c, i, s in items[k][1]:
            if i not in need: need.add(i); stack.append(i)
    H = {0: (grp.ID, 0), 1: (X3, 0), 2: (grp.ID, 2)}
    ties = {0: (L(p), L(q)), 2: (U, W)}
    calls = {0: 'h', 2: 'hj'}
    hyps = [('h', comb(L(p)), comb(L(q))), ('hj', comb(U), comb(W))]
    for k in sorted(need):
        if k < 3: continue
        rho, prf = items[k]
        P2, Q2, h = split_relator(rho)
        ties[k] = (P2, Q2); H[k] = (grp.e2g0(search.inv(h)), k)
        cert = []
        for c, i, s in prf:
            Hi, bi = H[i]
            cert.append((grp.mul(grp.e2g0(search.red(h + c)), Hi), bi, s))
        prem_idx = sorted(set(b for _, b, _ in cert))
        prems = [Pf(comb(ties[b][0]), comb(ties[b][1]), calls[b]) for b in prem_idx]
        cert2 = [(gg, prem_idx.index(b), s) for gg, b, s in cert]
        ns = '%s.Item%d' % (name, k)
        g = chains.Gen(ns)
        pf, K = chains.cert_chain(g, P2, Q2, prems, cert2)
        g.theorem('item', hyps, pf)
        calls[k] = '(Tristar3.%s.item %s h hj)' % (ns, LN)
        imps = [m[0] for m in mods if m[0].split('.')[-1].startswith('Item')]
        mods.append((ns, g, imps, 'Item %d: the relator %s of E, as a tie of two written words.' % (k, search.sh(rho)), ''))
        n = len(P2) + 6 * K; longest.append(n)
        row('  item %d: %s, the tie %s ~ %s; %d conjugates over items %s, %d laps, strings of %d letters'
            % (k, search.sh(rho), ''.join(P2), ''.join(Q2), len(prf), sorted(set(i for _, i, _ in prf)), K, n))
    # the letters
    last = len(items) - 1
    tf = grp.g0_to_e(grp.mul(grp.ev('T'), grp.inv(grp.ev('F'))))
    cf = search.reduce_to_empty(tf, [items[last][0]])
    Hl, bl = H[last]
    cert = [(grp.mul(grp.e2g0(c), Hl), 0, s) for c, i, s in cf]
    ns = '%s.Letters' % name
    g = chains.Gen(ns)
    pf, K = chains.cert_chain(g, ['T'], ['F'], [Pf(comb(ties[bl][0]), comb(ties[bl][1]), calls[bl])], cert)
    g.theorem('letters', hyps, pf)
    n = 1 + 6 * K; longest.append(n)
    row('  letters: T ~ F by %d conjugates of item %d, %d laps, strings of %d letters' % (len(cf), last, K, n))
    imps = [m[0] for m in mods if m[0].split('.')[-1].startswith('Item')]
    mods.append((ns, g, ['%s.Stage1' % name] + imps, 'The letters tied: from the premise and U ~ W, T ~ F.', ''))
    row('  the longest string %d letters' % max(longest))
    files = []
    for ns_, gg, imps_, doc, ex in mods:
        fn = ns_.replace('.', '_')
        text = module_text(ns_, [i.replace('.', '_') for i in imps_], doc, gg, ex)
        open(os.path.join(outdir, fn + '.lean'), 'w', encoding='utf-8').write(text)
        files.append(fn)
    return files


def write(outdir):
    os.makedirs(outdir, exist_ok=True)
    order = []
    for c in CLASSES:
        order.append(klass(*c, outdir, print))
    open(os.path.join(outdir, 'collapse5.order'), 'w').write('\n'.join(' '.join(f) for f in order) + '\n')


if __name__ == '__main__':
    if sys.argv[1] == 'write': write(sys.argv[2])
