"""The relabellings as frames: write SpineOrb, the corollaries of SpineCor with each orbit of the letter
relabellings proved once. Usage: gen_orbit.py SRC.lean OUT.lean OUT.tsv (SpineCor to SpineOrb; the namespaces
Cor and Orb). The optional arguments SRCNS DSTNS read explicit binders only, so they do not apply to SpineTwin, whose
exchanges are section variables in front of one word; no check runs them.

The six lines are fixed, as a set, by every relabelling s of the letters T, F, B: the line `b a a a ~ a a a c` goes to
the line `s(b) s(a) s(a) s(a) ~ s(a) s(a) s(a) s(c)`. So the frame (s(F), s(B), s(T)) carries the six clauses, which
are lines, and every corollary read at it is a theorem (the frame schema of SixCube3 at a frame of letters). A
corollary whose statement is the image under s of the statement of another, its representative, is that
representative read at the frame s: one application, the letters exchanged and the lines exchanged with them. The
representative of an orbit is its member with the shortest proof (corparse.size), provided the order stays well
founded (a member's proof names only corollaries before it); otherwise the first member in SpineCor's order. Every other corollary of
SpineCor is written here as it is there, its references to corollaries naming this file's.

Each line of OUT.tsv: name, kind (chain = proof kept, frame = read at a relabelling of its representative, same = the
same statement as its representative), representative, relabelling, chars in SpineCor, chars here."""
import itertools, re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import corparse as cp
from corparse import parse, args_of, binder_names, used_c

SRC, OUT, TSV = sys.argv[1:4]
SNS, DNS = (sys.argv[4], sys.argv[5]) if len(sys.argv) > 5 else ('Cor', 'Orb')
head, ths = parse(SRC)
ths = [t for t in ths if not t['name'].endswith('_reading')]
by = {t['name']: t for t in ths}
pos = {t['name']: i for i, t in enumerate(ths)}
PERMS = [dict(zip('FBT', p)) for p in itertools.permutations('FBT')]
def relabel(text, s):
    return re.sub(r'\b([FBT])\b', lambda m: s[m.group(1)], text)
def key(t): return t['binders'] + ' : ' + t['stmt']
idx = {}
for t in ths: idx.setdefault(key(t), []).append(t['name'])
REF0 = re.compile(r'\((?:' + SNS + r'\.)?([A-Za-z0-9_\']+)((?: [A-Za-z]+)+)\)')
class _Ref:
    # a reference to a theorem of the file, qualified or not, applied to section variables alone
    def finditer(self, text):
        return [m for m in REF0.finditer(text) if m.group(1) in by and all(a in cp.ORDER for a in m.group(2).split())]
    def sub(self, f, text):
        return REF0.sub(lambda m: f(m) if m.group(1) in by and all(a in cp.ORDER for a in m.group(2).split()) else m.group(0), text)
REF = _Ref()
def deps(t): return {m.group(1) for m in REF.finditer(t['body'])}

# the orbits
orbit = {}
for t in ths:
    if t['name'] in orbit: continue
    mem = set()
    for s in PERMS:
        mem |= set(idx.get(relabel(key(t), s), []))
    for n in mem: orbit[n] = sorted(mem, key=lambda n: pos[n])

# representatives: shortest proof first, kept only if the order stays well founded
rep = {}
def closure_ok(r, members):
    # r's own proof names corollaries; none of them may be read (transitively) from a member of r's orbit by frame
    seen, todo = set(), list(deps(by[r]))
    while todo:
        n = todo.pop()
        if n in seen: continue
        seen.add(n)
        if n in members and n != r: return False
        nr = rep.get(n)
        if nr is not None and nr != n: todo.append(nr)
        else: todo += list(deps(by[n]))
    return True
for t in ths:
    n = t['name']
    if n in rep: continue
    mem = orbit[n]
    cands = sorted(mem, key=lambda m: (cp.size(by[m]['body']), pos[m]))
    for r in cands:
        if closure_ok(r, set(mem)):
            break
    else:
        r = mem[0]
    for m in mem: rep[m] = r

# emit in an order where every proof names only earlier theorems
args = {}
done, order = set(), []
def visit(n, stack=()):
    if n in done: return
    assert n not in stack, ('cycle', stack + (n,))
    r = rep[n]
    if r != n: visit(r, stack + (n,))
    else:
        for d in sorted(deps(by[n]), key=lambda d: pos[d]): visit(d, stack + (n,))
    done.add(n); order.append(n)
for t in ths: visit(t['name'])

def rename_refs(body):
    def f(m):
        n = m.group(1)
        return f'({DNS}.{n} {" ".join(args[n])})'
    return REF.sub(f, body)

out, tsv = [], []
for n in order:
    t = by[n]; r = rep[n]
    if r == n:
        body = rename_refs(t['body']); kind, sname = 'chain', '-'
    else:
        tr_ = by[r]
        s = next(s for s in PERMS if relabel(key(tr_), s) == key(t))
        a = []
        for v in args[r]:
            if v in 'FBT': a.append(s[v])
            elif v in cp.LINES: a.append(v[0] + ''.join(s[c] for c in v[1:]))
            else: a.append(v)
        body = f'@{DNS}.{r} Word {" ".join(a)} {" ".join(binder_names(t["binders"]))}'.rstrip()
        ident = all(s[c] == c for c in 'FBT')
        kind = 'same' if ident else 'frame'
        sname = 'id' if ident else ''.join(s[c] for c in 'FBT')
    a_n = used_c(body + ' ' + t['binders'] + ' ' + t['stmt'])
    stmt_vars = set(used_c(t['binders'] + ' ' + t['stmt']))
    inc = [v for v in a_n if v not in stmt_vars]
    args[n] = a_n
    doc = (f'`{n}`: {t["doc"].strip("`").split("`")[0] if False else ""}' if False else None)
    if kind == 'chain':
        doc = t['doc']
    elif kind == 'same':
        doc = f'`{n}`: the statement of `{r}`'
    else:
        doc = f'`{n}`: `{r}` read at the relabelling (F, B, T) -> ({", ".join(sname)})'
    out.append((f'include {" ".join(inc)} in\n' if inc else '') +
               f'/-- {doc} -/\ntheorem {n} {t["binders"]} :\n    {t["stmt"]} :=\n  {body}\n')
    tsv.append((n, kind, r, sname, len(t['body']), len(body)))

hdr = head.replace(f'namespace {SNS}\n', f'namespace {DNS}\n').replace('public import SixRead\n', '')
hdr = re.sub(r'/-!.*?-/', '/-! The corollaries of the spine with the relabellings read as frames (generated by '
             '`lemmas/src/gen_orbit.py` from SpineCor): each orbit of the letter relabellings is proved once, at its '
             'representative, by the chain SpineCor gives it; every other member is the representative read at the '
             'frame of the relabelled letters, whose six clauses are the six lines exchanged. Each statement is '
             'the source file\'s, written again. No kernel proof is read; no axiom. -/', hdr, count=1, flags=re.S)
open(OUT, 'w', encoding='utf-8').write(hdr + '\n'.join(out) + f'\nend TriStar\n\nend {DNS}\nend Spine\nend Tristar3\n')
with open(TSV, 'w', encoding='utf-8') as f:
    f.write('name\tkind\trep\trelabel\tcor_chars\torb_chars\n')
    for row in tsv: f.write('\t'.join(map(str, row)) + '\n')
ks = {}
for row in tsv: ks[row[1]] = ks.get(row[1], 0) + 1
print(f'ORBIT:{len(tsv)}:{ks.get("chain",0)}:{ks.get("frame",0)}:{ks.get("same",0)}:'
      f'{sum(r[4] for r in tsv)}:{sum(r[5] for r in tsv)}')
