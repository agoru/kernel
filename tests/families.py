"""The groups that a shell has room for (python3 -I families.py; standard library only).

G_0 is given by s = x^3, t = x^3 y^3 and c = x^2 with s^2, t^3, c^3, (t s)^2 and s c = c s; S_3 = <s, t> acts on the six
places at a TriStar and Z_6 = <s, c> on the six at a host. y^3 = t s t^-1. A place is a leg with one of its two sides.
 F1 Strands. A strand is a row of hosts, each joined to the next by a TriStar, and it is copied once for each element of
    a finite group W with generators w_1, ..., w_n. For involutions the row has n - 2 hosts, and one TriStar joins the
    free leg j of the copies w and w w_j; for any generators it has 2 n - 2 hosts, and one TriStar joins the free leg j
    of the copy w to the free leg n + j of the copy w w_j. On the part so built s, t and c hold their relations wherever
    they are defined, every orbit at a TriStar and at a host has six places, the part is connected and holds a loop, and
    for involutions it has 3 |W| (n - 2) / 2 TriStars, |W| (n - 2) hosts and 3 |W| (n - 2) / 2 legs in its boundary, all
    at TriStars.
 F2 The loads. The string of the load j leads the place a_w to a_(w w_j), for every w, along places of the part alone;
    at involutions it is a conjugate of x^3, and it is the move s at a place of a boundary leg. Seen for the Coxeter
    groups A3, B3, H3, A4 and D4, and for Q8, SL(2,3), which is an image of the braids of three strands, and Z_7.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import enumerate_cosets, certify   # noqa: E402

RESULTS = []


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


# ---------------------------------------------------------------- finite groups, as permutations
def times(p, q):
    """p first, then q"""
    return tuple(q[k] for k in p)


def generated(gens):
    one = tuple(range(len(gens[0])))
    seen, todo = {one: 0}, [one]
    for g in todo:
        for a in gens:
            h = times(g, a)
            if h not in seen:
                seen[h] = len(seen)
                todo.append(h)
    return seen


def coxeter(bonds, n):
    """the Coxeter group with the bonds given, 2 where none is given, as the permutations of its own elements"""
    rels = [[2 * i, 2 * i] for i in range(n)]
    rels += [[2 * i, 2 * j] * bonds.get((i, j), 2) for i, j in itertools.combinations(range(n), 2)]
    table = enumerate_cosets(n, rels)
    assert certify(table, rels)
    return [tuple(row[2 * i] for row in table) for i in range(n)]


def matrices(gens, p):
    """2 x 2 matrices modulo p as permutations of the rows of two numbers"""
    rows = list(itertools.product(range(p), repeat=2))
    return [tuple(rows.index(tuple(sum(r[i] * m[i][j] for i in range(2)) % p for j in range(2))) for r in rows)
            for m in gens]


A4, D4 = {(0, 1): 3, (1, 2): 3, (2, 3): 3}, {(0, 1): 3, (0, 2): 3, (0, 3): 3}
INVOLUTIONS = {'A3': (coxeter({(0, 1): 3, (1, 2): 3}, 3), 24), 'B3': (coxeter({(0, 1): 3, (1, 2): 4}, 3), 48),
               'H3': (coxeter({(0, 1): 3, (1, 2): 5}, 3), 120), 'A4': (coxeter(A4, 4), 120),
               'D4': (coxeter(D4, 4), 192)}
OTHERS = {'Q8': (matrices([((0, 1), (2, 0)), ((1, 1), (1, 2))], 3), 8),
          'SL(2,3)': (matrices([((1, 1), (0, 1)), ((1, 0), (2, 1))], 3), 24),
          'Z7': ([tuple((k + 1) % 7 for k in range(7)), tuple((k + 3) % 7 for k in range(7))], 7)}


# ---------------------------------------------------------------- F1, F2: strands
def tristar(s, t, p, q, name):
    """a new TriStar at the legs of the places p and q, with p carried to q by y^3 = s t; its third leg is new"""
    f, g = (name, 0), (name, 1)
    s.update({f: g, g: f})
    t.update({p: f, f: s[q], s[q]: p, s[p]: q, q: g, g: s[p]})


def strand(hosts):
    """a row of hosts, each joined to the next by a TriStar: s, t and c on its places, and a place at each free leg"""
    s, t, c = {}, {}, {}
    for h, k, e in itertools.product(range(hosts), range(3), range(2)):         # the host h, its leg k, the side e
        s[h, k, e], c[h, k, e] = (h, k, 1 - e), (h, (k + 1) % 3, e)
    for h in range(hosts - 1):
        tristar(s, t, (h, 1, 0), (h + 1, 0, 0), ('row', h))
    return s, t, c, [p for p in sorted(c) if p[2] == 0 and p not in t]


def walk(part, p, string):
    """the place p moved by a string of s, t, c and their inverses S, T, C, or None where it would leave the part"""
    for ch in string:
        p = part[ch].get(p)
        if p is None:
            return None
    return p


def paths(part, start):
    """a string from the place start to each place of the part"""
    way, todo = {start: ''}, [start]
    for p in todo:
        for ch in 'stcTC':
            q = part[ch].get(p)
            if q is not None and q not in way:
                way[q] = way[p] + ch
                todo.append(q)
    return way


def closed_part(s, t, c):
    inverse = [{v: k for k, v in m.items()} for m in (s, t, c)]
    return {'s': s, 't': t, 'c': c, 'S': inverse[0], 'T': inverse[1], 'C': inverse[2]}


def back(string):
    return string[::-1].swapcase()


def strands(gens, involutions):
    """the part made of a strand for each element, its start places and the strings of the loads"""
    return joined({w: [times(w, a) for a in gens] for w in generated(gens)}, len(gens), involutions)


def joined(images, n, involutions):
    """the same for a set of points with the n images of each under the generators"""
    elements = {w: k for k, w in enumerate(images)}
    hosts = n - 2 if involutions else 2 * n - 2
    s0, t0, c0, free = strand(hosts)
    assert len(free) == hosts + 2 == (n if involutions else 2 * n)
    s, t, c = ({(w, k): (w, v) for w in elements for k, v in m.items()} for m in (s0, t0, c0))
    for w in elements:
        for j, v in enumerate(images[w]):
            if not involutions:
                tristar(s, t, (w, free[j]), (v, free[n + j]), (w, j))
            elif elements[w] < elements[v]:
                tristar(s, t, (w, free[j]), (v, free[j]), (w, j))
    way = paths(closed_part(s0, t0, c0), free[0])
    ends = [way[p] for p in free]
    loads = [ends[j] + 'st' + back(ends[j if involutions else n + j]) for j in range(n)]
    return closed_part(s, t, c), {w: (w, free[0]) for w in elements}, loads, ends


def orbits(part, letters, places):
    out, seen = [], set()
    for p in places:
        if p not in seen:
            o = {walk(part, p, u) for u in letters}
            seen |= o
            out.append(o)
    return out


ok1, ok2, seen = True, True, []
for name, (gens, order), involutions in ([(k, v, True) for k, v in INVOLUTIONS.items()]
                                         + [(k, v, False) for k, v in OTHERS.items()]):
    part, start, loads, ends = strands(gens, involutions)
    n, places = len(gens), set(part['s'])
    stars = orbits(part, ('', 's', 't', 'tt', 'st', 'stt'), part['t'])
    hosts = orbits(part, ('', 's', 'c', 'cc', 'sc', 'scc'), part['c'])
    ok1 = ok1 and len(start) == order and all(len(o) == 6 for o in stars + hosts)
    ok1 = ok1 and all(walk(part, p, 'ss') == p for p in places)
    ok1 = ok1 and all(walk(part, p, 'ttt') == p == walk(part, p, 'tsts') for p in part['t'])
    ok1 = ok1 and all(walk(part, p, 'ccc') == p == walk(part, p, 'scSC') for p in part['c'])
    legs = len(places) // 2
    at_star = sum(p not in part['c'] for p in places) // 2                       # legs whose host is outside
    at_host = sum(p not in part['t'] for p in places) // 2                       # legs whose TriStar is outside
    loops = legs - at_star - at_host - len(stars) - len(hosts) + 1
    ok1 = ok1 and len(paths(part, start[tuple(range(len(gens[0])))])) == len(places) and loops > 0
    if involutions:
        ok1 = ok1 and (len(stars), len(hosts), at_star, at_host) == (3 * order * (n - 2) // 2, order * (n - 2),
                                                                      3 * order * (n - 2) // 2, 0)
    for j, a in enumerate(gens):
        ok2 = ok2 and all(walk(part, start[w], loads[j]) == start[times(w, a)] for w in start)
        if involutions:
            third = [walk(part, start[w], ends[j] + 't') for w in start]
            ok2 = ok2 and all(p not in part['c'] and walk(part, p, 's' + back(ends[j] + 't')) == start[times(w, a)]
                              for p, w in zip(third, start))
    seen.append('%s %d TriStars, %d hosts, %d boundary legs' % (name, len(stars), len(hosts), at_star + at_host))
check('F1 a strand for each element of a finite group makes a part that is connected and holds a loop', ok1,
      '; '.join(seen))
check('F2 the string of a load leads the start of each strand to the start of the strand where the generator leads it, '
      'and at involutions it is x^3 at a boundary leg', ok2)

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
