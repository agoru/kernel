"""Bounded least tie on odd words: closed words over F B T and words P w (w a variable word at the end).
Laws (name, lhs, rhs, fol): lhs -> rhs anywhere, followed by at least `fol` letters. Derived ties applied in any
odd window. Pulls: two letters in front or behind cancel. Optional proof edges."""
import itertools, sys
from collections import defaultdict, deque
def words(N):
    out = []
    for n in range(1, N + 1, 2):
        out += [''.join(p) for p in itertools.product('FBT', repeat=n)]
        out += [''.join(p) + 'w' for p in itertools.product('FBT', repeat=n - 1)]
    return out
def saturate(N, laws, goals=(), proofs=False, verbose=False):
    W = words(N); par = {w: w for w in W}
    adj = defaultdict(list) if proofs else None
    def find(x):
        r = x
        while par[r] != r: r = par[r]
        if not proofs:
            while par[x] != r: par[x], x = r, par[x]
        return r
    def union(a, b, why):
        ra, rb = find(a), find(b)
        if ra == rb: return False
        if proofs:
            par[ra] = rb; adj[a].append((b, why)); adj[b].append((a, ('rev', why)))
        else:
            par[max(ra, rb, key=lambda s: (len(s), s))] = min(ra, rb, key=lambda s: (len(s), s))
        return True
    done = lambda: goals and all(find(a) == find(b) for a, b in goals)
    byn = defaultdict(list)
    for w in W: byn[len(w)].append(w)
    rnd = 0; changed = True
    while changed and not done():
        changed = False; rnd += 1
        for s in W:
            n = len(s)
            for nm, a, b, fol in laws:
                i = s.find(a)
                while i != -1:
                    if i + len(a) + fol <= n:
                        t = s[:i] + b + s[i + len(a):]
                        if union(s, t, ('law', nm, i)): changed = True
                    i = s.find(a, i + 1)
            for m in range(1, n, 2):
                for i in range(0, n - m + 1):
                    x = s[i:i + m]
                    if 'w' in x and i + m != n: continue
                    r = find(x)
                    if r != x:
                        t = s[:i] + r + s[i + m:]
                        if t in par and union(s, t, ('win', i, x, r)): changed = True
        for n in byn:
            if n < 3: continue
            cls = defaultdict(list)
            for s in byn[n]: cls[find(s)].append(s)
            for mem in cls.values():
                if len(mem) < 2: continue
                byF, byB = defaultdict(list), defaultdict(list)
                for s in mem:
                    byF[s[:2]].append(s)
                    if s[-1] != 'w' and s[-2] != 'w': byB[s[-2:]].append(s)
                for d, kind in ((byF, 'pF'), (byB, 'pB')):
                    for ss in d.values():
                        for s2 in ss[1:]:
                            t1, t2 = (ss[0][2:], s2[2:]) if kind == 'pF' else (ss[0][:-2], s2[:-2])
                            if union(t1, t2, (kind, ss[0], s2)): changed = True
        if verbose: print('round', rnd, flush=True)
    def path(a, b):
        prev = {a: None}; q = deque([a])
        while q:
            s = q.popleft()
            if s == b: break
            for t, why in adj[s]:
                if t not in prev: prev[t] = (s, why); q.append(t)
        if b not in prev: return None
        out = []; s = b
        while prev[s] is not None: s0, why = prev[s]; out.append((s0, s, why)); s = s0
        return out[::-1]
    return find, (path if proofs else None)
L = {  # laws as (name, lhs, rhs, fol)
 'zxxx': ('zxxx', 'BTTT', 'TTTF', 1), 'yxxx': ('yxxx', 'FTTT', 'TTTB', 1), 'xyyy': ('xyyy', 'TFFF', 'FFFB', 1),
 'zyyy': ('zyyy', 'BFFF', 'FFFT', 1), 'xzzz': ('xzzz', 'TBBB', 'BBBF', 1), 'yzzz': ('yzzz', 'FBBB', 'BBBT', 1),
 'ft': ('ft', 'FTF', 'TFT', 0), 'bt': ('bt', 'BTB', 'TBT', 0), 'fb': ('fb', 'FBF', 'BFB', 0),
 'sq': ('sq', 'FF', 'TT', 1), 'sqB': ('sqB', 'BB', 'TT', 1),
 'lapF': ('lapF', 'FFFFFF', 'TTTTTT', 1), 'lapB': ('lapB', 'BBBBBB', 'TTTTTT', 1),
}
G = {  # goals as statements with w
 'zxxx': ('BTTTw', 'TTTFw'), 'yxxx': ('FTTTw', 'TTTBw'), 'xyyy': ('TFFFw', 'FFFBw'), 'zyyy': ('BFFFw', 'FFFTw'),
 'xzzz': ('TBBBw', 'BBBFw'), 'yzzz': ('FBBBw', 'BBBTw'), 'ft': ('FTF', 'TFT'), 'bt': ('BTB', 'TBT'), 'fb': ('FBF', 'BFB'),
 'sq': ('FFw', 'TTw'), 'sqB': ('BBw', 'TTw'), 'lapF': ('FFFFFFw', 'TTTTTTw'), 'lapB': ('BBBBBBw', 'TTTTTTw'),
}
if __name__ == '__main__':
    N = int(sys.argv[1]); hyp = sys.argv[2].split(',')
    find, _ = saturate(N, [L[h] for h in hyp], verbose=True)
    print(N, hyp, {g: find(a) == find(b) for g, (a, b) in G.items() if g not in hyp})
