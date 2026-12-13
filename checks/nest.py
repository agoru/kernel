"""The plain 3+1 writing against the act's writing, on the terms of the act (python3 -I nest.py; standard library
only). Exact: a union-find over every term of 1, 3, 5, 7 letters, each rule applied at every subterm.

The plain writing: the nesting tie [[a b c] d e] ~ [a [b c d] e] ~ [a b [c d e]] (N1 ~ N2, with its dual N2 ~ N3),
and the plain centre, the front [y x w] ~ [x z w] ~ [z y w] and the back [w y x] ~ [w x z] ~ [w z y]; a term is read
plainly as the string of its letters. The act's writing: the lift [[a b c] d e] ~ [a b [c d e]], the centre rule
[c [d e f] g] ~ [c f [e d g]] and the clauses of the centre tie, the front [y z w] ~ [x x w] ~ [z y w] and the back
[w x y] ~ [w z z] ~ [w y x]. rho applies the duality (x and z exchanged, every triplet read backwards) to the content
of every middle place. Checks, at 1, 3, 5, 7 letters, each a comparison of partitions:
  (1) the nesting tie alone has 3^n classes, exactly the terms with one string;
  (2) with the plain centre its classes are those of M = <x, y, z | yx = xz = zy> on the strings, 2^(n+1) - 1;
  (3) rho is injective on the terms of each count, so a bijection of them (it keeps the count by construction), and it
      carries the plain writing's classes onto the act's;
  (4) rho is an involution and commutes with the duality;
  (5) rho of each rule, at the root: the lift goes to N1 ~ N3, the centre rule to N2 ~ N3, the front and the back of
      the centre tie to the plain front and back; the number of instances checked is printed (the lift and the
      centre rule have none below 5 letters).
  (6) the same on the schema itself, with the variables as symbols: rho takes [c [d e f] g] ~ [c f [e d g]] to
      [c [f* e d*] g] ~ [c f* [e d* g]], N2 ~ N3, and [[a b c] d e] ~ [a b [c d e]] to [[a b* c] d* e] ~
      [a b* [c d* e]], N1 ~ N3: both images compared with these forms, and their nesting pair read off.
[string identity, NOTE lines] N1 ~ N2 ~ N3 holds in M: the three nestings have one plain string. Each line names the
count it was computed at.
Marks: the ties are exact. A class count ("3^n classes", "2^(n+1) - 1") says also that no further terms are tied: that
half is a separation in the term model, never a step of the kernel.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import sys
from itertools import product
L='xyz'
def terms(n):
    if n==1: return list(L)
    out=[]
    for i in range(1,n-1,2):
        for j in range(1,n-i,2):
            k=n-i-j
            if k<1 or k%2==0: continue
            for a in terms(i):
                for b in terms(j):
                    for c in terms(k): out.append((a,b,c))
    return out
from functools import lru_cache
terms=lru_cache(None)(terms)
def size(t): return 1 if isinstance(t,str) else size(t[0])+size(t[1])+size(t[2])
def rewrites(t,rules):
    """all terms one rule-application away (at any position)"""
    out=[]
    for r in rules: out+=r(t)
    if not isinstance(t,str):
        a,b,c=t
        for a2 in rewrites(a,rules): out.append((a2,b,c))
        for b2 in rewrites(b,rules): out.append((a,b2,c))
        for c2 in rewrites(c,rules): out.append((a,b,c2))
    return out
def classes(n,rules):
    T=terms(n); idx={t:i for i,t in enumerate(T)}; p=list(range(len(T)))
    def f(i):
        while p[i]!=i: p[i]=p[p[i]]; i=p[i]
        return i
    for t in T:
        for u in rewrites(t,rules):
            a,b=f(idx[t]),f(idx[u])
            if a!=b: p[a]=b
    return T,[f(idx[t]) for t in T]
def sym3(t,A,B,C):
    out=[]
    if t in (A,B,C): out+=[s for s in (A,B,C) if s!=t]
    return out
# --- the plain writing
def nest(t):
    out=[]
    if isinstance(t,str): return out
    a,b,c=t
    if not isinstance(a,str):           # N1 = [[a b c] d e]
        (a1,b1,c1)=a; d,e=b,c
        out+=[(a1,(b1,c1,d),e),(a1,b1,(c1,d,e))]
    if not isinstance(b,str):           # N2 = [a [b c d] e]
        (b1,c1,d1)=b
        out+=[((a,b1,c1),d1,c),(a,b1,(c1,d1,c))]
    if not isinstance(c,str):           # N3 = [a b [c d e]]
        (c1,d1,e1)=c
        out+=[((a,b,c1),d1,e1),(a,(b,c1,d1),e1)]
    return out
def plain_front(t):
    if isinstance(t,str): return []
    a,b,w=t
    if isinstance(a,str) and isinstance(b,str): return [(p,q,w) for (p,q) in sym3(a+b,'yx','xz','zy')]
    return []
def plain_back(t):
    if isinstance(t,str): return []
    w,a,b=t
    if isinstance(a,str) and isinstance(b,str): return [(w,p,q) for (p,q) in sym3(a+b,'yx','xz','zy')]
    return []
# --- the act's writing
def lift(t):
    out=[]
    if isinstance(t,str): return out
    a,b,c=t
    if not isinstance(a,str): (a1,b1,c1)=a; out.append((a1,b1,(c1,b,c)))
    if not isinstance(c,str): (c1,d1,e1)=c; out.append(((a,b,c1),d1,e1))
    return out
def centre(t):
    out=[]
    if isinstance(t,str): return out
    c,m,g=t
    if not isinstance(m,str): (d,e,f)=m; out.append((c,f,(e,d,g)))
    if not isinstance(g,str): (e,d,g1)=g; out.append((c,(d,e,m),g1))
    return out
def d_front(t):
    if isinstance(t,str): return []
    a,b,w=t
    if isinstance(a,str) and isinstance(b,str): return [(p,q,w) for (p,q) in sym3(a+b,'yz','xx','zy')]
    return []
def d_back(t):
    if isinstance(t,str): return []
    w,a,b=t
    if isinstance(a,str) and isinstance(b,str): return [(w,p,q) for (p,q) in sym3(a+b,'xy','zz','yx')]
    return []
# --- the duality and rho
SW={'x':'z','y':'y','z':'x'}
def dual(t):
    if isinstance(t,str): return SW[t]
    a,b,c=t; return (dual(c),dual(b),dual(a))
def rho(t):
    if isinstance(t,str): return t
    a,b,c=t; return (rho(a),dual(rho(b)),rho(c))
# --- M's classes on strings
def string(t):
    if isinstance(t,str): return t
    return string(t[0])+string(t[1])+string(t[2])
def mclasses(n):
    S=[''.join(s) for s in product(L,repeat=n)]; idx={s:i for i,s in enumerate(S)}; p=list(range(len(S)))
    def f(i):
        while p[i]!=i: p[i]=p[p[i]]; i=p[i]
        return i
    for s in S:
        for k in range(n-1):
            pr=s[k:k+2]
            if pr in ('yx','xz','zy'):
                for q in ('yx','xz','zy'):
                    u=s[:k]+q+s[k+2:]; a,b=f(idx[s]),f(idx[u])
                    if a!=b: p[a]=b
    return {s:f(idx[s]) for s in S}
def same_partition(keys1,keys2):
    """two labelings of the same list define one partition"""
    m1={};m2={}
    for a,b in zip(keys1,keys2):
        if m1.setdefault(a,b)!=b or m2.setdefault(b,a)!=a: return False
    return True
RESULTS=[]
def check(name, good, info=''):
    RESULTS.append(bool(good))
    print(('PASS ' if good else 'FAIL ') + name + ((': ' + str(info)) if info != '' else ''))
def note(name, value):
    """a string identity that cannot fail, printed and kept out of ALL"""
    print('NOTE [string identity] ' + name + ': ' + str(value))
def nest_kind(u, v):
    """the root nesting pair (u, v): 'N1N2', 'N1N3', 'N2N3' in either order, or None"""
    out = set()
    for t in (u, v):
        if isinstance(t, str): return None
    a, b = u, v
    shapes = []
    for t in (a, b):
        a1, b1, c1 = t
        ks = []
        if not isinstance(a1, str): ks.append(('N1', (a1[0], a1[1], a1[2], b1, c1)))
        if not isinstance(b1, str): ks.append(('N2', (a1, b1[0], b1[1], b1[2], c1)))
        if not isinstance(c1, str): ks.append(('N3', (a1, b1, c1[0], c1[1], c1[2])))
        shapes.append(ks)
    for ka, pa in shapes[0]:
        for kb, pb in shapes[1]:
            if pa == pb and ka != kb:
                out.add(''.join(sorted((ka, kb))))
    return out
for n in (1,3,5,7):
    T,c_nest=classes(n,[nest]); k_nest=len(set(c_nest))
    one_string=same_partition(c_nest,[string(t) for t in T])
    check('(1) one sort: the nesting tie alone has 3^n = %d classes (the count a separation in the term model), '
          'exactly the fibres of the plain string (every place read alike); computed to %d letters' % (3**n, n),
          k_nest==3**n and one_string, k_nest)
    T,c_pl=classes(n,[nest,plain_front,plain_back]); k_pl=len(set(c_pl))
    M=mclasses(n)
    pl_is_M=same_partition(c_pl,[M[string(t)] for t in T])
    check('(2) with the plain centre: the classes of M, 2^(n+1) - 1 = %d (the count a separation in the term model); '
          'computed to %d letters' % (2**(n+1)-1, n),
          k_pl==2**(n+1)-1 and pl_is_M, k_pl)
    T2,c_d=classes(n,[lift,centre,d_front,d_back]); idx2={t:i for i,t in enumerate(T2)}
    # T and T2 are one list of terms, and rho keeps the count: the injectivity test carries the check
    bij=len({rho(t) for t in T})==len(T)
    carry=all(rho(t) in idx2 for t in T) and same_partition(c_pl,[c_d[idx2[rho(t)]] for t in T])
    check('(3) rho is injective on the %d terms, so a bijection of them, and carries the plain classes onto the '
          'act\'s; computed to %d letters' % (len(T), n), bij and carry)
    inv=all(rho(rho(t))==t and rho(dual(t))==dual(rho(t)) for t in T)
    check('(4) rho is an involution and commutes with the duality; computed to %d letters' % n, inv)
    img=True
    seen={'lift':0,'centre rule':0,'front':0,'back':0}
    for t in T2:
        for u in lift(t):
            img &= 'N1N3' in (nest_kind(rho(t), rho(u)) or set()); seen['lift']+=1
        for u in centre(t):
            img &= 'N2N3' in (nest_kind(rho(t), rho(u)) or set()); seen['centre rule']+=1
        for u in d_front(t):
            img &= rho(u) in plain_front(rho(t)); seen['front']+=1
        for u in d_back(t):
            img &= rho(u) in plain_back(rho(t)); seen['back']+=1
    check('(5) rho of each rule at the root: the lift to N1 ~ N3, the centre rule to N2 ~ N3, the front and the back '
          'of the centre tie to the plain front and back; computed to %d letters' % n, img,
          'instances checked: ' + ', '.join('%s %d' % kv for kv in seen.items()))
    note('N1 ~ N2 ~ N3 holds in M: the three nestings have one plain string, at %d letters' % n,
         all(len({string(t)} | {string(u) for u in nest(t)})==1 for t in T))
# (6) the same on the schema itself: the variables are leaves named by letters, rho of a variable written as the
# variable, its duality as the name with a star; the duality reads a triplet backwards and stars each part
def sstar(t):
    if isinstance(t, str): return t[:-1] if t.endswith('*') else t + '*'
    a, b, c = t; return (sstar(c), sstar(b), sstar(a))
def srho(t):
    if isinstance(t, str): return t
    a, b, c = t; return (srho(a), sstar(srho(b)), srho(c))
# each rule: its two sides, the stated images of the two sides, the nesting pair
SCHEMA = {
    'the centre rule [c [d e f] g] ~ [c f [e d g]]':
        (('c', ('d', 'e', 'f'), 'g'), ('c', 'f', ('e', 'd', 'g')),
         ('c', ('f*', 'e', 'd*'), 'g'), ('c', 'f*', ('e', 'd*', 'g')), 'N2N3'),
    'the lift [[a b c] d e] ~ [a b [c d e]]':
        ((('a', 'b', 'c'), 'd', 'e'), ('a', 'b', ('c', 'd', 'e')),
         (('a', 'b*', 'c'), 'd*', 'e'), ('a', 'b*', ('c', 'd*', 'e')), 'N1N3')}
for name, (u, v, wu, wv, want) in SCHEMA.items():
    ru, rv = srho(u), srho(v)
    check('(6) on the schema, rho of %s is %s ~ %s, as stated, the nesting pair %s'
          % (name, ru, rv, want[:2] + ' ~ ' + want[2:]), (ru, rv) == (wu, wv) and want in (nest_kind(ru, rv) or set()))
ok=all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
