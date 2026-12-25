"""The subsumed chains of a file, for the generators of lean/: each theorem that another one carries is that one applied.

The six exchanges are fixed, as a set, by every relabelling s of the letters T, F, B: the exchange
`[p q [q q q]] ~ [q q [q r q]]` goes to `[s(p) s(q) [s(q) s(q) s(q)]] ~ [s(q) s(q) [s(q) s(r) s(q)]]`, the line
`e{s(p)}{s(q)}{s(r)}`, and the five letter-free lines go to themselves. So a chain read at the frame
(s(F), s(B), s(T)), its word variables put to words, is a chain: its letters are exchanged, its exchanges are exchanged
with them. A chain X of a file is carried by a chain Y written before it (in the file, or in a file given as earlier)
when X's statement is Y's read at a relabelling s with each word variable of Y put to a word of X's statement, its two
sides in their order or exchanged, and the lines of Y, relabelled, are among X's (with the meet, the nest and the pull
in front when the sides are exchanged, for `Base6.symm`). X's proof is then one application of Y: the letters passed as
s(F), s(B), s(T), each exchange as its image, each word variable as its word, under `Base6.symm` when the sides are
exchanged. Its statement and its binders stay as they are; only its proof and its doc comment change, and a line it
binds that Y does not use is let pass by a `set_option` of the unused-variable linter in front of it.

A theorem takes part when it is a chain: its binders the signature (`Word`, `tri`, `F`, `B`, `T`, `K`), lines and word
variables (`(w : Word)`), its statement one tie `K u v` (or `∀ w : Word, K u v`, the words bound there taken by a
`fun` in its proof). The binders are its section variables (those it includes, by `include` or by naming them, with
those their types name, each read in its own section) and its own, in order; a file with an `omit` is not read. A
chain that no chain before it carries keeps its proof; it is the one that the others cite, so a proof the pass writes
names a theorem before it, and never one that a chain before it carries (in an earlier file too). A chain carried by
one before it whose own proof is as short as the application or shorter keeps it, unless that proof is one
application of a chain that one before it carries, and is not cited either: what it carries, the chain before it
carries. A proof of several steps that the pass does not write keeps the names it has. No chain is cited whose proof
reaches a theorem of the kernel read over the lines (`prelude/SixRead`), and no chain of a file that imports
`SixRead`, itself or through the files it imports, is cited in a file that does not. Where a chain written later carries an earlier one and is not carried by it, it
is moved in front of the earlier one if nothing it names is written between them, and otherwise the earlier one is
moved behind it if nothing from there to the later one names it; no move crosses a line that opens or closes a section
or a namespace or says which variables a theorem reads. The doc comment of a chain it rewrites names the chain it is
read from; a count of steps in it, which is the cited chain's, gives way to the name.

    relabel(text, priors=()) -> (text, rows)
    priors: (module, text) of files the file may import, read as written before it; a module cited is imported
    rows: (name, cited, relabelling, instance, sides exchanged, chars before, chars after)
"""
import os
import re
from collections import defaultdict

LEAN = os.path.dirname(os.path.abspath(__file__))


def priors_of(*paths):
    """the files `prelude/ENative`, `results/HostBonds`, ... of lean/, as written there, for `relabel`'s priors"""
    return [(p.split('/')[-1], open(os.path.join(LEAN, p + '.lean'), encoding='utf-8').read()) for p in paths]


def built(folder):
    """the files of lean/FOLDER in the order its check.sh builds them (its ORDER)"""
    text = open(os.path.join(LEAN, folder, 'check.sh'), encoding='utf-8').read()
    return [folder + '/' + m for m in re.search(r'^ORDER="([^"]*)"$', text, re.M).group(1).split()]


# the files built before results/: prelude/, then lemmas/, each in its order; every generator of results/ reads them as
# written before its own file
EARLIER = tuple(built('prelude') + built('lemmas'))

LETTERS = ('F', 'B', 'T')
CORE = ('carry', 'pullF', 'pullB', 'meet', 'nest')
SYMM = ('meet', 'nest', 'pullF')
EXCH = re.compile(r'e[FBT]{3}')
CORE_TYPE = {'carry': '∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)',
             'pullF': '∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v',
             'pullB': '∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v',
             'meet': '∀ a b c : Word, K a c → K b c → K a b',
             'nest': '∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)'}


def line_type(n):
    """the type of the line of the prelude named n: one of the five, or the exchange, a closed tie at its pivot"""
    if n in CORE_TYPE:
        return CORE_TYPE[n]
    p, q, r = n[1:]
    return f'K (tri {p} {q} (tri {q} {q} {q})) (tri {q} {q} (tri {q} {r} {q}))'
START = re.compile(r'^(?:(?:theorem|include|omit|end|section|variable|namespace|open|set_option|def|abbrev|'
                   r'noncomputable|private|protected|lemma|example|instance|universe|import|module|public|prelude)\b'
                   r'|/-|--|#|@\[)')
PERMS = [dict(zip(LETTERS, q)) for q in
         (('F', 'B', 'T'), ('F', 'T', 'B'), ('B', 'F', 'T'), ('B', 'T', 'F'), ('T', 'F', 'B'), ('T', 'B', 'F'))]
ID = PERMS[0]


def groups(s):
    """the binder groups at the head of s, `(a b : ty)` or `{a b : ty}`, and the rest of s after them"""
    out, i = [], 0
    while True:
        while i < len(s) and s[i] in ' \n\t':
            i += 1
        if i >= len(s) or s[i] not in '({':
            return out, s[i:]
        open_, close = s[i], ')' if s[i] == '(' else '}'
        d, j = 0, i
        while True:
            c = s[j]
            if c in '({[':
                d += 1
            elif c in ')}]':
                d -= 1
                if d == 0:
                    break
            j += 1
        inner = s[i + 1:j]
        names, ty = inner.split(' : ', 1) if ' : ' in inner else (inner, '')
        for n in names.split():
            out.append((n, ty.strip(), open_ == '('))
        i = j + 1


def section_vars(text):
    """the section variables in order (name, type, explicit), and the names a plain `include` lists"""
    vs, inc = [], set()
    for m in re.finditer(r'^variable ((?:.*\n)(?:  .*\n)*)', text, re.M):
        g, _ = groups(m.group(1).replace('\n', ' '))
        vs += g
    for m in re.finditer(r'^include ([^\n]*)$', text, re.M):
        if not m.group(1).endswith(' in'):
            inc |= set(m.group(1).split())
    return vs, inc


def names_in(s):
    return set(re.findall(r"(?<![\w.'@])[A-Za-z_][\w']*", s))


def included(vs, inc, header):
    """the section variables a theorem binds: those included or named, with those their types name"""
    by = {n: ty for n, ty, _ in vs}
    want = (inc | names_in(header)) & set(by)
    todo = list(want)
    while todo:
        n = todo.pop()
        for m in names_in(by[n]) & set(by):
            if m not in want:
                want.add(m); todo.append(m)
    return [v for v in vs if v[0] in want]


def commented(text):
    """the offsets where a comment is open, as Lean reads `--`, `/-` and `-/` from left to right"""
    marks, depth, i = [], 0, 0
    outside, inside = re.compile(r'--|/-|-/'), re.compile(r'/-|-/')
    while True:
        m = (outside if depth == 0 else inside).search(text, i)
        if m is None:
            break
        if m.group() == '--':
            j = text.find('\n', m.end()); j = len(text) if j < 0 else j
            marks.append((m.start(), j)); i = j; continue
        if m.group() == '/-':
            if depth == 0:
                start = m.start()
            depth += 1
        elif depth > 0:
            depth -= 1
            if depth == 0:
                marks.append((start, m.end()))
        i = m.end()
    return marks


def blocks(text):
    """the theorems of a file: (start, end, include-in list, name, header, body), end exclusive"""
    lines = text.split('\n')
    pos, off = [], 0
    for ln in lines:
        pos.append(off); off += len(ln) + 1
    marks, k = commented(text), 0
    out, i = [], 0
    while i < len(lines):
        m = re.match(r'theorem (\S+)', lines[i])
        while k < len(marks) and marks[k][1] <= pos[i]:
            k += 1
        if not m or (k < len(marks) and marks[k][0] <= pos[i]):
            i += 1; continue
        j = i + 1
        while j < len(lines) and lines[j] and not START.match(lines[j]):
            j += 1
        inc_in = None
        b = i - 1
        if b >= 0 and lines[b].endswith('-/'):
            while b >= 0 and not lines[b].startswith('/--'):
                b -= 1
            b -= 1
        if b >= 0 and re.match(r'include .* in$', lines[b]):
            inc_in = set(lines[b][len('include '):-len(' in')].split())
        src = '\n'.join(lines[i:j])
        if ':=' not in src:
            i = j; continue
        h, body = src.split(':=', 1)
        out.append((pos[i], pos[j] if j < len(lines) else len(text), inc_in, m.group(1), h[len('theorem ') + len(m.group(1)):], body))
        i = j
    return out


def chain_of(text, vs, inc, blk):
    """the binders of a chain in order, as (name, kind, explicit, from the section), and its statement; None when it
    is no chain"""
    _, _, inc_in, name, header, body = blk
    own, rest = groups(header)
    rest = rest.strip()
    if not rest.startswith(':'):
        return None
    stmt = ' '.join(rest[1:].split())
    pi = re.match(r'∀ ((?:\w+ )*\w+) : Word, (K .*)$', stmt)    # words bound in the statement, its proof a `fun`
    if pi:
        stmt = pi.group(2)
    secs = included(vs, (inc | (inc_in or set())), header)
    binders = []
    for (n, ty, ex), sec in [(v, True) for v in secs] + [(v, False) for v in own]:
        if n == 'Word':
            kind = 'sort'
        elif n in ('tri', 'K'):
            kind = n
        elif n in LETTERS:
            kind = 'letter'
        elif n in CORE or EXCH.fullmatch(n):
            if ' '.join(ty.split()) != line_type(n):
                return None      # a binder named as a line, of another type: no chain
            kind = 'line'
        elif ty == 'Word':
            kind = 'word'
        else:
            return None
        binders.append((n, kind, ex, sec))
    binders += [(n, 'word', True, 'pi') for n in (pi.group(1).split() if pi else ())]
    if any(k == 'word' and not ex for n, k, ex, _ in binders):
        return None
    words = {n for n, k, _, _ in binders if k == 'word'}
    if set(names_in(stmt)) - words - {'K', 'tri', 'F', 'B', 'T'}:
        return None
    tie = parse_tie(stmt)
    if tie is None or not words <= names_in(stmt):
        return None
    return binders, tie


def parse_word(tk, i):
    if tk[i] == '(':
        if tk[i + 1] != 'tri':
            raise ValueError
        a, i = parse_word(tk, i + 2)
        b, i = parse_word(tk, i)
        c, i = parse_word(tk, i)
        if tk[i] != ')':
            raise ValueError
        return (a, b, c), i + 1
    if tk[i] == ')':
        raise ValueError
    return tk[i], i + 1


def parse_tie(stmt):
    tk = re.findall(r'\(|\)|[^\s()]+', stmt)
    if not tk or tk[0] != 'K':
        return None
    try:
        u, i = parse_word(tk, 1)
        v, i = parse_word(tk, i)
    except (ValueError, IndexError):
        return None
    return (u, v) if i == len(tk) else None


def render(w):
    return w if isinstance(w, str) else '(tri ' + ' '.join(render(x) for x in w) + ')'


def match(p, w, s, words, sig):
    """p, a side of the cited chain, read at the relabelling s with its word variables put to words of w"""
    if isinstance(p, str):
        if p in words:
            if p in sig:
                return sig[p] == w
            sig[p] = w
            return True
        return w == s.get(p, p)
    return not isinstance(w, str) and all(match(a, b, s, words, sig) for a, b in zip(p, w))


def key(w, words):
    """the cited chain's side at depth two: a word variable, a letter, or the act with the kinds of its places"""
    k1 = lambda x: 'v' if isinstance(x, str) and x in words else ('t' if not isinstance(x, str) else x)
    return k1(w) if isinstance(w, str) else ('t',) + tuple(k1(x) for x in w)


def keys_over(w, words, inv):
    """the keys of every side that w is an instance of, its letters read back through inv"""
    def opts1(x):
        if isinstance(x, str):
            return ['v'] if x in words else [inv.get(x, x), 'v']
        return ['t', 'v']
    if isinstance(w, str):
        return opts1(w)
    out = ['v']
    for a in opts1(w[0]):
        for b in opts1(w[1]):
            for c in opts1(w[2]):
                out.append(('t', a, b, c))
    return out


class Chain:
    def __init__(self, name, binders, tie, blk=None):
        self.name, self.binders, self.blk = name, binders, blk
        self.S, self.T = tie
        self.words = {n for n, k, _, _ in binders if k == 'word'}
        self.lines = {n for n, k, _, _ in binders if k == 'line'}
        self.key = (key(self.S, self.words), key(self.T, self.words))


def cite(X, Y):
    """the application of Y that proves X, with its relabelling, whether it puts words, whether it exchanges the
    sides and the lines of X it leaves unused; None when Y does not carry X"""
    for swap in (False, True):
        A, Bw = (X.T, X.S) if swap else (X.S, X.T)
        for s in PERMS:
            sig = {}
            if not (match(Y.S, A, s, Y.words, sig) and match(Y.T, Bw, s, Y.words, sig)):
                continue
            need = {relabel_line(n, s) for n in Y.lines} | (set(SYMM) if swap else set())
            if not need <= X.lines:
                continue
            args = []
            for n, k, ex, _ in Y.binders:
                if not ex:
                    continue
                if k in ('tri', 'K', 'sort'):
                    args.append({'sort': 'Word'}.get(k, n))
                elif k == 'letter':
                    args.append(s[n])
                elif k == 'line':
                    args.append(relabel_line(n, s))
                else:
                    args.append(render(sig[n]))
            app = '(' + ' '.join([Y.name] + args) + ')'
            if swap:
                app = '(Base6.symm meet nest pullF ' + app + ')'
            vals = list(sig.values())
            inst = not (all(isinstance(x, str) and x in X.words for x in vals) and len(set(vals)) == len(vals))
            return app, s, inst, swap, X.lines - need
    return None


def relabel_line(n, s):
    return 'e' + ''.join(s[c] for c in n[1:]) if EXCH.fullmatch(n) else n


def file_chains(text, qual=''):
    """the chains of a file in order, and its blocks: each block read with the variables of its own section (those of
    the whole file where it has one section or none); a file with an `omit` is not read"""
    secs = list(re.finditer(r'^section (\S+)$', text, re.M))
    if re.search(r'^omit ', text, re.M):
        return None, None        # an `omit` takes variables out of a theorem: not read
    spans = []
    for s in secs:
        e = re.search(r'^end %s$' % re.escape(s.group(1)), text[s.end():], re.M)
        spans.append((s.end(), s.end() + (e.start() if e else len(text))))
    if not secs:
        spans = [(0, len(text))]    # no section: the variables, if any, hold to the end of the file
    scope = [section_vars(text[a:b]) for a, b in spans] if len(spans) > 1 else [section_vars(text)]
    bl = blocks(text)
    out = []
    for b in bl:
        k = next((i for i, (a, e) in enumerate(spans) if a <= b[0] < e), None)
        vs, inc = scope[k] if k is not None else ([], set())
        c = chain_of(text, vs, inc, b)
        out.append(Chain(qual + b[3], *c, blk=b) if c else None)
    return out, bl


class Index:
    def __init__(self):
        self.by = defaultdict(list)
        self.read = set()        # the chains read from another: never cited
        self.names = set()       # every chain of the earlier files, by its name there
        self.kernel = set()      # the declarations whose proof reaches a theorem of the kernel

    def add(self, Y):
        self.by[Y.key].append(Y)

    def find(self, X, skip=None):
        """the first chain of the index that carries X"""
        seen = set()
        for swap in (False, True):
            A, Bw = (X.T, X.S) if swap else (X.S, X.T)
            for s in PERMS:
                inv = {v: k for k, v in s.items()}
                for ka in keys_over(A, X.words, inv):
                    for kb in keys_over(Bw, X.words, inv):
                        for Y in self.by.get((ka, kb), ()):
                            if id(Y) in seen or Y is skip:
                                continue
                            seen.add(id(Y))
                            c = cite(X, Y)
                            if c:
                                return Y, c
        return None


def unit_start(lines, i):
    """the first line of the theorem at line i with what is written in front of it: options, include, doc"""
    b = i
    if b > 0 and lines[b - 1].endswith('-/'):
        b -= 1
        while b > 0 and not lines[b].startswith('/--'):
            b -= 1
    while b > 0 and re.match(r'(?:include|set_option) .* in$', lines[b - 1]):
        b -= 1
    return b


def offsets(text):
    pos, off = [], 0
    for ln in text.split('\n'):
        pos.append(off)
        off += len(ln) + 1
    return pos


SCOPE = re.compile(r'^(?:section|end|namespace|variable|omit|open)\b|^include (?!.* in$)', re.M)


def move_once(text, pidx):
    """move one chain that carries an earlier chain, and is not carried by it, in front of it, or else, where the
    later one names a theorem written between them, the earlier one behind it; None when none. No move crosses a line
    that opens or closes a section or a namespace or says which variables a theorem reads"""
    chains, bl = file_chains(text)
    if chains is None:
        return None
    lines = text.split('\n')
    pos = offsets(text)
    line_of = {p: k for k, p in enumerate(pos)}
    names = {b[3]: k for k, b in enumerate(bl)}
    idx, roots = Index(), []
    for k, X in enumerate(chains):
        if X is None:
            continue
        if idx.find(X) or pidx.find(X):
            continue
        idx.add(X)
        roots.append((k, X))
    for ky, Y in roots:
        for kx, X in roots:
            if kx >= ky:
                break
            if cite(X, Y) is None or cite(Y, X) is not None:
                continue
            sx, sy = unit_start(lines, line_of[bl[kx][0]]), unit_start(lines, line_of[bl[ky][0]])
            if SCOPE.search(text[pos[sx]:bl[ky][1]]):
                continue
            unit = text[pos[sy]:bl[ky][1]]
            between = {b[3] for b in bl[kx:ky]}
            if not names_in(unit) & between:
                end = bl[ky][1] + (1 if text[bl[ky][1]:bl[ky][1] + 1] == '\n' else 0)
                return text[:pos[sx]] + unit + ('\n' if not unit.endswith('\n') else '') + '\n' + \
                    text[pos[sx]:pos[sy]] + text[end:]
            if not any(bl[kx][3] in names_in(text[pos[unit_start(lines, line_of[b[0]])]:b[1]]) for b in bl[kx + 1:ky + 1]):
                xunit = text[pos[sx]:bl[kx][1]]
                rest = text[bl[kx][1]:bl[ky][1]]
                return text[:pos[sx]] + rest + ('' if rest.endswith('\n\n') else '\n') + xunit + text[bl[ky][1]:]
    return None


def redoc(seg, rep, s, inst, swap):
    """the doc comment that ends seg, the one of the theorem after it, says which theorem it is read from: what it
    says of a theorem it is read from (`SAID`), or else a count of steps, which is the cited theorem's, gives way to
    the name; any other text keeps it, the name after it"""
    m = re.search(r'/--((?:(?!-/).)*?)\s*-/(\n(?:include .* in\n)?)$', seg, re.S)
    if m is None:
        return seg
    frame = ', '.join(s[L] for L in LETTERS)
    said = f'`{rep}`'
    if s != ID:
        said += f' read at the relabelling (F, B, T) -> ({frame})'
    if inst:
        said += ' at the words of this statement'
    if swap:
        said += ', its sides exchanged'
    if said == f'`{rep}`':
        said += ', the same statement'
    doc = m.group(1)
    n = re.search(r'[:,] \d+ steps?$', doc)
    r = list(SAID.finditer(doc))
    if r:
        doc = doc[:r[-1].start()] + ('(' + said + ')' if r[-1].group().startswith('(') else said) + doc[r[-1].end():]
    elif n:
        doc = doc[:n.start()] + ': ' + said
    else:
        doc = doc + ' (' + said + ')'
    return seg[:m.start()] + '/--' + doc + ' -/' + m.group(2)


# what a doc comment says of the theorem it is read from, as `redoc` writes it: written again, it gives way
_SAID = (r"`[\w.']+`(?: read at the relabelling \(F, B, T\) -> \([FBT], [FBT], [FBT]\)"
         r"(?: at the words of this statement)?(?:, its sides exchanged)?"
         r"| at the words of this statement(?:, its sides exchanged)?|, its sides exchanged|, the same statement)")
SAID = re.compile(r"\(" + _SAID + r"\)|" + _SAID)


# the module of the kernel's theorems read over the lines (`prelude/SixRead`): a proof that reaches one of them rests on a
# theorem of the kernel, and no chain the pass cites may
KERNEL_READINGS = 'SixRead'
DECL = re.compile(r"^(?:(?:private|protected|noncomputable|public)\s+)*(?:theorem|def|abbrev|lemma) ([^\s(:{\[]+)", re.M)
NAME = re.compile(r"(?<![\w.'])@?([A-Za-z_][\w'.]*[\w'])")


def namespaces(text):
    """the namespaces a file opens, in order, as parts, the root `Tristar3` left out"""
    return [p for n in re.findall(r'^namespace (\S+)$', text, re.M) for p in n.split('.') if p != 'Tristar3']


def uncommented(text):
    """text with every comment blanked, offsets kept"""
    out, last = [], 0
    for a, b in commented(text):
        out.append(text[last:a]); out.append(re.sub(r'[^\n]', ' ', text[a:b])); last = b
    out.append(text[last:])
    return ''.join(out)


def resolve(n, ns, known):
    """the declaration Lean reads the name n at, written inside the namespaces ns: the innermost first"""
    n = n[len('Tristar3.'):] if n.startswith('Tristar3.') else n
    for i in range(len(ns), -1, -1):
        q = '.'.join(ns[:i] + [n])
        if q in known:
            return q
    return None


def kernel_reach(priors):
    """the declarations of the earlier files whose proof reaches a theorem of the kernel read over the lines
    (`KERNEL_READINGS`), directly or through other declarations, by their names as `prior_index` reads them"""
    deps, alias = {}, {}
    files = []
    for mod, t in priors:
        ns = namespaces(t)
        qual = ''.join(n + '.' for n in re.findall(r'^namespace (\S+)$', t, re.M) if n != 'Tristar3')
        u = uncommented(t)
        ms = list(DECL.finditer(u))
        for i, m in enumerate(ms):
            q = '.'.join(ns + [m.group(1)])
            alias[q] = qual + m.group(1)
            deps[q] = None
            files.append((mod, ns, q, u[m.end():ms[i + 1].start() if i + 1 < len(ms) else len(u)]))
    reach, users = set(), defaultdict(set)
    for mod, ns, q, body in files:
        if mod == KERNEL_READINGS:
            reach.add(q)
            continue
        for n in set(NAME.findall(body)):
            r = resolve(n, ns, deps)
            if r is not None and r != q:
                users[r].add(q)
    todo = list(reach)
    while todo:
        for u in users.get(todo.pop(), ()):
            if u not in reach:
                reach.add(u); todo.append(u)
    return {alias[q] for q in reach} | reach


def imports(text):
    """the modules a file imports"""
    return re.findall(r'^(?:public )?(?:meta )?import (\S+)$', text, re.M)


def kernel_modules(priors):
    """the earlier files that import the kernel's theorems read over the lines (`KERNEL_READINGS`), themselves or
    through the earlier files they import"""
    ims = {mod: set(imports(t)) for mod, t in priors}
    out = {KERNEL_READINGS} & set(ims)
    grew = True
    while grew:
        grew = False
        for mod, i in ims.items():
            if mod not in out and (KERNEL_READINGS in i or i & out):
                out.add(mod); grew = True
    return out


def reaches_kernel(body, ns, known):
    """body names a declaration of known (names that reach a theorem of the kernel), as Lean reads it from ns"""
    return any(resolve(n, ns, known) is not None for n in set(NAME.findall(uncommented(body))))


def prior_index(priors, avoid=frozenset()):
    """the chains of the earlier files that no chain before them carries: each one that is carried is that chain's
    corollary, and what it carries the chain before it carries too, so a chain is never read from a corollary. A
    chain whose proof reaches a theorem of the kernel is never offered (`kernel_reach`), nor a chain of the files of
    avoid"""
    idx = Index()
    idx.kernel = kernel_reach(priors)
    for mod, t in priors:
        if mod in avoid:
            continue
        ns = re.findall(r'^namespace (\S+)$', t, re.M)
        qual = ''.join(n + '.' for n in ns if n != 'Tristar3')
        chains, _ = file_chains(t, qual)
        for Y in chains or ():
            if Y is None:
                continue
            idx.names.add(Y.name)
            if Y.name in idx.kernel:
                continue
            if idx.find(Y) is None:
                Y.module = mod
                idx.add(Y)
            else:
                idx.read.add(Y.name)
    return idx


def one_application(proof):
    """the theorem that proof applies, when it is one application (under `Base6.symm` or not) of words and names,
    in parentheses or not, its arguments explicit (`@`) or not"""
    b = proof.strip()
    m = re.fullmatch(r'fun [\w ]+ => (.*)', b, re.S)
    if m:
        b = m.group(1).strip()
    while b.startswith('(') and b.endswith(')') and balanced(b[1:-1]):
        b = b[1:-1].strip()
    m = re.fullmatch(r'Base6\.symm meet nest pullF \((.*)\)', b, re.S)
    if m and balanced(m.group(1)):
        b = m.group(1).strip()
    m = re.fullmatch(r'@?([\w.]+)((?:\s+(?:[\w.]+|\(tri [\w ()]*\)))*)', b)
    return m.group(1) if m else None


def balanced(s):
    """no parenthesis of s closes one that s does not open"""
    d = 0
    for c in s:
        d += (c == '(') - (c == ')')
        if d < 0:
            return False
    return d == 0


def cites_read(proof, local, idx, pidx, ns):
    """proof is one application of a theorem that a chain before it carries: a chain of its own file (local, with
    idx) or of an earlier file (pidx), by the name Lean reads it at from the namespaces ns the proof is written in,
    the innermost first"""
    n = one_application(proof)
    if n is None:
        return False
    here = {'.'.join(ns + [m]): m for m in local}
    q = resolve(n, ns, here.keys() | pidx.names)
    if q in here:
        return here[q] in idx.read
    return q is not None and q in pidx.read


def relabel(text, priors=()):
    reading = kernel_modules(priors)
    pidx = prior_index(priors, frozenset() if set(imports(text)) & (reading | {KERNEL_READINGS}) else reading)
    for _ in range(1000):
        t = move_once(text, pidx)
        if t is None:
            break
        text = t
    chains, bl = file_chains(text)
    if chains is None:
        return text, []
    local = {X.name for X in chains if X is not None}
    ns = namespaces(text)
    kernel = set(pidx.kernel)     # the names whose proof reaches a theorem of the kernel, this file's added in order
    off_unused = {o for o in ('unusedVariables', 'unusedSectionVars')
                  if re.search(r'^set_option linter.%s false$' % o, text, re.M)}
    idx = Index()
    rows, edits, used = [], [], set()
    for b, X in zip(bl, chains):
        if X is None:
            if reaches_kernel(b[5], ns, kernel):
                kernel.add('.'.join(ns + [b[3]]))      # a theorem that is no chain marks the chains that cite it
            continue
        hit = idx.find(X) or pidx.find(X)
        if hit is None:
            if reaches_kernel(b[5], ns, kernel):
                kernel.add('.'.join(ns + [X.name]))      # it rests on a theorem of the kernel: never cited
            else:
                idx.add(X)
            continue
        Y, (app, s, inst, swap, unused) = hit
        old = b[5]
        lead = '\n  ' if old.startswith('\n') else ' '
        pi = [n for n, _, _, bs in X.binders if bs == 'pi']
        if pi:
            app = 'fun ' + ' '.join(pi) + ' => ' + app
        if len(lead + app) >= len(old) and not cites_read(old, local, idx, pidx, ns):
            idx.read.add(X.name)     # it keeps its proof, but what it carries Y carries: it is not cited
            continue
        idx.read.add(X.name)
        opts = []
        for o, sec in (('unusedSectionVars', True), ('unusedVariables', False)):
            if o not in off_unused and any(n in unused and bs == sec for n, k, _, bs in X.binders):
                opts.append(f'set_option linter.{o} false in\n')
        edits.append((b, lead + app, Y.name, s, inst, swap, ''.join(opts)))
        rows.append((b[3], Y.name, ''.join(s[L] for L in LETTERS), inst, swap, len(old), len(lead + app)))
        if getattr(Y, 'module', None):
            used.add(Y.module)
    lines = text.split('\n')
    pos = offsets(text)
    line_of = {p: k for k, p in enumerate(pos)}
    out, last = [], 0
    for b, new, rep, s, inst, swap, opts in sorted(edits, key=lambda e: e[0][0]):
        start, end = b[0], b[1]
        blk = text[start:end]
        h = blk.split(':=', 1)[0]
        tail = blk[len(h) + 2 + len(b[5]):]
        seg = redoc(text[last:start], rep, s, inst, swap)
        if opts:
            u = pos[unit_start(lines, line_of[start])] - last
            seg = seg[:u] + opts + seg[u:]
        out.append(seg)
        out.append(h + ':=' + new + tail)
        last = end
    out.append(text[last:])
    text = ''.join(out)
    for mod in sorted(used):
        if not re.search(r'^(?:public )?import %s$' % re.escape(mod), text, re.M):
            ims = list(re.finditer(r'^(?:public )?import \S+$', text, re.M))
            at = ims[-1].end() if ims else text.index('prelude\n') + len('prelude')
            text = text[:at] + '\npublic import ' + mod + text[at:]
    if rows:
        i = text.find('/-!')
        j = text.find('-/', i)
        assert i >= 0 and j > i, 'a module docstring to note the citations in'
        text = text[:j].rstrip() + '\n\n' + NOTE + '\n' + text[j:]
    return text, rows


NOTE = ('A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a\n'
        'relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over\n'
        'lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its\n'
        'image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof\n'
        'is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.')
