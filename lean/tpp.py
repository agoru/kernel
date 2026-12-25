"""T++: the kernel's data format, read and written here. Each module of ternary/ after the prelude has one source,
modules/<Module>/<Module>.tpp, or modules/<Module>/<Module>.<law>.tpp where a law has chains of its own, and
modules/kernel.tpp names the tree's law and the order of the modules. `emit.py` reads them through `load` and writes
the Lean; this file writes no Lean.

A source is a format line, the module and its uses, the module's doc, then sections, items of keyed rows, and a proof
block after each item, one proof line per row, over the kernel's one carrier. Its lines:

    -- T++ 0.1                          the format line
    module NAME                         the module
    uses A, B                           the modules it imports (no line when it imports none); then one blank line
    -- text                             a line of the module's doc (Markdown; `--` alone for an empty line), before its
                                        first element, then one blank line
    section TEXT                        a section of the Lean file, its heading
    horn NAME                           a derived rule of the emitter's table (`emit.HORN`), written at this place
    frame NAME: W, W, W                 a frame: the words its letters `x`, `y`, `z` are read as
      image RULE := NAME                  for each rule that names a letter, the theorem written before that is its
                                          image, or a rule of the law when the frame relabels the letters
    ties [LABEL [[TITLE]]]              an item of closed ties: its rows, then its proof block; LABEL, a label for
                                        the statement its rows prove, and a title
      -- text                            a line of the doc of the row below
      (NAME): u, v in Word, P ~ Q : U ~ V    a row: the theorem NAME, its variables, its premises (a derived rule's),
                                        its tie; `(NAME): U ~ V` with no variable and no premise
    proof                               the proofs of the item above, one line per row, in the rows' order
      (NAME) PROOF

    W     ::= x | y | z | VAR | _ | [W W W]          a letter of the frame, a variable, a hole (in a proof), the act
    PROOF ::= NAME(ARG, ...)                         a rule, a derived rule or a theorem applied; ARG ::= W | PROOF | K,
                                                     a numeral (the K-th premise: premise(K))

A row's variables are declared `u, v in Word`: the one type. A row's premises are ties, written before its last ` : `;
a premise of any other form has no writing here. No other line has a form: no definition, type, relation, alias, cited
fact, fixture, shared hypothesis or prose but the docs.

One writing per content: `loads` reads a text and refuses it unless `dumps` of its reading gives the text back, byte for
byte. So a source has one form, and every source is what this file writes from its content. Data that the grammar has
no form for (an entry of another kind, a key of another name, a leaf that is no name) is written by `dumps` as a line of
JSON, which `loads` refuses: the data can be given, but not written as T++.

The LaTeX form: `tex` prints a source in LaTeX, line by line (`\\tdoc`, `\\tsection`, `\\thorn`,
`\\tframe` and `\\timage`, the environments `tties` with a row `\\tit{NAME}{ROW}` each and `tproof` with a proof
`\\pit{NAME}{PROOF}` each), a word with the article's `\\tri{a}{b}{c}`, a tie with `\\tie`, a proof as
`\\tp{NAME}(ARG,\\ ARG)`; `loads_tex` reads it back, and refuses a text that is not what `tex` writes from its
reading. So the LaTeX of a source has one writing, and reads back to the source's data. A document that prints it
defines the macros: `\\tdoc`, `\\tsection`, `\\thorn` and `\\tp` of one argument, `\\timage`, `\\tit` and `\\pit` of two,
`\\tframe` of four, the environment `tmodule` of two (the module and its uses), `tties` of an optional title and the
label, and `tproof` of none.
"""
import json
import re
import unicodedata

FORMAT = '-- T++ 0.1'
IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
LABEL = re.compile(r'^[a-z]+:[A-Za-z0-9:._-]+$')
TIES = re.compile(r'^ties(?: (\S+)(?: \[([^\[\]]*)\])?)?$')
TOKEN = re.compile(r"\s*(\[|\]|\(|\)|,|~|[^\s\[\](),~]+)")


class TppError(Exception):
    """a text that is not T++, with the line it stops at"""


# ---- writing

def word(w):
    """a word: a leaf as it stands, the act as `[a b c]`; any other value as a proof, which no reader takes for a
    word"""
    if isinstance(w, list) and len(w) == 4 and w[0] == 'tri':
        return '[' + ' '.join(word(a) for a in w[1:]) + ']'
    if isinstance(w, list) and w and isinstance(w[0], str):
        return proof(w)
    return w if isinstance(w, str) else json.dumps(w, ensure_ascii=False)


def proof(p):
    """a proof: `head(arg, ...)`, an argument a word, a proof or a numeral"""
    if isinstance(p, list) and p and isinstance(p[0], str) and p[0] != 'tri':
        return p[0] + '(' + ', '.join(proof(a) if isinstance(a, list) and a and a[0] != 'tri'
                                      else str(a) if isinstance(a, int) and not isinstance(a, bool)
                                      else word(a) for a in p[1:]) + ')'
    return word(p)


def doc_lines(text, indent):
    return [indent + ('-- ' + t if t else '--') for t in text.split('\n')]


THEOREM = ('name', 'doc', 'vars', 'premises', 'lhs', 'rhs', 'proof')


def name(n):
    """a name: a letter, a variable, a hole `_`, a module, a rule or a theorem"""
    return isinstance(n, str) and bool(IDENT.match(n))


def is_word(w):
    """a word of the grammar: a name, or the act at three words"""
    return name(w) or (isinstance(w, list) and len(w) == 4 and w[0] == 'tri' and all(is_word(a) for a in w[1:]))


def is_proof(p):
    """a proof of the grammar: a name applied to arguments, each a word, a proof or a numeral"""
    return (isinstance(p, list) and len(p) >= 1 and name(p[0]) and p[0] != 'tri'
            and all(is_word(a) or is_proof(a) or (type(a) is int and a >= 0) for a in p[1:]))


def plain(t):
    """a text of a doc, a section or a title: no line break of its own and no invisible character (a bidirectional
    override, a line or paragraph separator), which an editor could show as other than the text is"""
    return isinstance(t, str) and not any(unicodedata.category(c) in ('Cc', 'Cf', 'Zl', 'Zp') for c in t)


def written(e):
    """whether an entry has a writing in T++: else `dumps` writes it as JSON"""
    if not isinstance(e, dict):
        return False
    if set(e) == {'section'}:
        return plain(e['section'])
    if set(e) == {'horn'}:
        return name(e['horn'])
    if set(e) in ({'item'}, {'item', 'title'}):
        return (isinstance(e['item'], str) and bool(LABEL.match(e['item']))
                and plain(e.get('title', '')) and not re.search(r'[\[\]]', e.get('title', '')))
    if set(e) == {'frame', 'letters', 'images'}:
        return (name(e['frame']) and isinstance(e['letters'], list) and len(e['letters']) == 3
                and all(is_word(w) for w in e['letters'])
                and isinstance(e['images'], dict) and all(name(k) and name(v) for k, v in e['images'].items()))
    if not ({'name', 'vars', 'lhs', 'rhs', 'proof'} <= set(e) <= set(THEOREM)):
        return False
    d = e.get('doc', ' x ')
    return (name(e['name']) and isinstance(e['vars'], list) and all(name(v) for v in e['vars'])
            and isinstance(d, str) and len(d) >= 2 and d[0] == ' ' and d[-1] == ' '
            and all(plain(t) for t in d[1:-1].split('\n'))
            and isinstance(e.get('premises', []), list)
            and all(isinstance(q, list) and len(q) == 2 and all(is_word(w) for w in q) for q in e.get('premises', []))
            and is_word(e['lhs']) and is_word(e['rhs']) and is_proof(e['proof']))


def row(e):
    head = []
    if e['vars']:
        head.append(', '.join(e['vars']) + ' in Word')
    head += [word(a) + ' ~ ' + word(b) for a, b in e.get('premises', [])]
    tie = word(e['lhs']) + ' ~ ' + word(e['rhs'])
    return '  (' + e['name'] + '): ' + (', '.join(head) + ' : ' if head else '') + tie


def dumps(d):
    """the T++ text of a module's data: {"module", "imports", "doc", "entries"}"""
    if not (isinstance(d, dict) and set(d) == {'module', 'imports', 'doc', 'entries'} and name(d['module'])
            and isinstance(d['imports'], list) and all(name(m) for m in d['imports'])
            and isinstance(d['doc'], str) and all(plain(t) for t in d['doc'].split('\n'))
            and isinstance(d['entries'], list)):
        return json.dumps(d, ensure_ascii=False) + '\n'
    o = [FORMAT, 'module ' + str(d['module'])]
    if d['imports']:
        o.append('uses ' + ', '.join(str(m) for m in d['imports']))
    o.append('')
    o += doc_lines(d['doc'], '')
    item, head = [], []

    def close():
        if item or head:
            o.append('')
            o.append('ties' + (' ' + head[0]['item'] + (' [' + head[0]['title'] + ']' if 'title' in head[0] else '')
                               if head else ''))
            head.clear()
            for e in item:
                if 'doc' in e:
                    o.extend(doc_lines(e['doc'][1:-1], '  '))
                o.append(row(e))
            o.append('proof')
            o.extend('  (' + e['name'] + ') ' + proof(e['proof']) for e in item)
            item.clear()

    for e in d['entries']:
        if written(e) and 'name' in e:
            item.append(e)
            continue
        close()
        if written(e) and 'item' in e:
            head.append(e)
            continue
        o.append('')
        if not written(e):
            o.append(json.dumps(e, ensure_ascii=False))
        elif 'section' in e:
            o.append('section ' + e['section'])
        elif 'horn' in e:
            o.append('horn ' + e['horn'])
        else:
            o.append('frame ' + e['frame'] + ': ' + ', '.join(word(w) for w in e['letters']))
            o.extend('  image ' + k + ' := ' + v for k, v in e['images'].items())
    close()
    return '\n'.join(o) + '\n'


def dumps_kernel(law, order):
    return FORMAT + '\nkernel\nlaw ' + law + '\norder ' + ', '.join(order) + '\n'


# ---- reading

class Terms:
    """the tokens of one line's terms, read left to right"""

    def __init__(self, text, where):
        self.toks, self.i, self.where, pos = [], 0, where, 0
        while pos < len(text):
            m = TOKEN.match(text, pos)
            if not m:
                break
            self.toks.append(m.group(1))
            pos = m.end()
        if text[pos:].strip():
            raise TppError(f'{where}: {text[pos:]!r} is no token of T++')

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def take(self, want=None):
        t = self.peek()
        if t is None or (want is not None and t != want):
            raise TppError(f'{self.where}: {want or "a term"} expected, not {t or "the end of the line"}')
        self.i += 1
        return t

    def leaf(self):
        t = self.take()
        if not IDENT.match(t):
            raise TppError(f'{self.where}: {t!r} is not a name')
        return t

    def word(self):
        if self.peek() == '[':
            self.take('[')
            w = ['tri', self.word(), self.word(), self.word()]
            self.take(']')
            return w
        if self.i + 1 < len(self.toks) and self.toks[self.i + 1] == '(':
            raise TppError(f'{self.where}: {self.toks[self.i]}(...) is not a word: a word applies no map')
        return self.leaf()

    def proof(self):
        h = self.leaf()
        self.take('(')
        out = [h]
        while self.peek() != ')':
            if len(out) > 1:
                self.take(',')
            t = self.peek()
            if t is not None and t.isdigit():
                self.take()
                out.append(int(t))
            elif t is not None and IDENT.match(t) and self.i + 1 < len(self.toks) and self.toks[self.i + 1] == '(':
                out.append(self.proof())
            else:
                out.append(self.word())
        self.take(')')
        return out

    def tie(self):
        a = self.word()
        self.take('~')
        return [a, self.word()]

    def end(self):
        if self.peek() is not None:
            raise TppError(f'{self.where}: {" ".join(self.toks[self.i:])!r} after the end of the term')


def name_after(line, key, where):
    n = line[len(key):]
    if not IDENT.match(n):
        raise TppError(f'{where}: {n!r} is not a name')
    return n


def loads(text, path='<tpp>'):
    """the data of a module's T++ text; a text not written as `dumps` writes it is refused"""
    lines = text.split('\n')
    if lines[-1] != '':
        raise TppError(f'{path}: the text does not end with a line break')
    lines.pop()
    at = lambda k: f'{path}:{k + 1}'
    if not lines or lines[0] != FORMAT:
        raise TppError(f'{at(0)}: the format line {FORMAT!r} is missing')
    if len(lines) < 2 or not lines[1].startswith('module '):
        raise TppError(f'{at(1)}: the line `module NAME` is missing')
    d = {'module': name_after(lines[1], 'module ', at(1)), 'imports': [], 'doc': '', 'entries': []}
    k = 2
    if k < len(lines) and lines[k].startswith('uses '):
        d['imports'] = [m.strip() for m in lines[k][5:].split(',')]
        for m in d['imports']:
            if not IDENT.match(m):
                raise TppError(f'{at(k)}: {m!r} is not a module name')
        k += 1
    if k >= len(lines) or lines[k] != '':
        raise TppError(f'{at(k)}: a blank line after the module and its uses')
    k += 1
    doc = []
    while k < len(lines) and lines[k].startswith('--'):
        doc.append(doc_text(lines[k], '', at(k)))
        k += 1
    d['doc'] = '\n'.join(doc)
    while k < len(lines):
        if lines[k] != '':
            raise TppError(f'{at(k)}: a blank line before each element')
        k += 1
        if k >= len(lines):
            raise TppError(f'{at(k)}: an element after the blank line')
        line = lines[k]
        if line.startswith('section '):
            d['entries'].append({'section': text_of(line[len('section '):], at(k))})
            k += 1
        elif line.startswith('horn '):
            d['entries'].append({'horn': name_after(line, 'horn ', at(k))})
            k += 1
        elif line.startswith('frame '):
            head, _, ws = line[len('frame '):].partition(': ')
            if not IDENT.match(head):
                raise TppError(f'{at(k)}: {head!r} is not a frame name')
            t = Terms(ws, at(k))
            letters = [t.word()]
            for _ in range(2):
                t.take(',')
                letters.append(t.word())
            t.end()
            images = {}
            k += 1
            while k < len(lines) and lines[k].startswith('  image '):
                r, sep, thm = lines[k][len('  image '):].partition(' := ')
                if not sep or not IDENT.match(r) or not IDENT.match(thm):
                    raise TppError(f'{at(k)}: an image is `image RULE := THEOREM`')
                if r in images:
                    raise TppError(f'{at(k)}: a second image of {r}')
                images[r] = thm
                k += 1
            d['entries'].append({'frame': head, 'letters': letters, 'images': images})
        elif TIES.match(line):
            lab, title = TIES.match(line).groups()
            if lab is not None and not LABEL.match(lab):
                raise TppError(f'{at(k)}: {lab!r} is not a label of the article (`kind:name`)')
            if lab is None and d['entries'] and 'name' in d['entries'][-1]:
                raise TppError(f'{at(k)}: an item with no label right after an item is the same item, and T++ writes '
                               'it so: write its rows in the item above, or put a label, a section or a rule between')
            if title is not None:
                text_of(title, at(k))
            if lab is not None:
                d['entries'].append({'item': lab, **({'title': title} if title is not None else {})})
            k += 1
            rows = []
            while k < len(lines) and lines[k].startswith('  '):
                doc = []
                while k < len(lines) and lines[k].startswith('  --'):
                    doc.append(doc_text(lines[k], '  ', at(k)))
                    k += 1
                if k >= len(lines) or not lines[k].startswith('  ('):
                    raise TppError(f'{at(k)}: a row `(NAME): ...` after its doc')
                e = read_row(lines[k], at(k))
                if doc:
                    e = {'name': e['name'], 'doc': ' ' + '\n'.join(doc) + ' ',
                         **{a: b for a, b in e.items() if a != 'name'}}
                rows.append(e)
                k += 1
            if not rows:
                raise TppError(f'{at(k)}: an item of no row')
            if k >= len(lines) or lines[k] != 'proof':
                raise TppError(f'{at(k)}: the item\'s proof block, `proof`, after its rows')
            k += 1
            for e in rows:
                want = '  (' + e['name'] + ') '
                if k >= len(lines) or not lines[k].startswith(want):
                    raise TppError(f'{at(k)}: the proof of {e["name"]}, `{want.strip()} PROOF`, in the order of the '
                                   'rows')
                pt = lines[k][len(want):]
                if not re.match(r"^[A-Za-z_][A-Za-z0-9_']*\(", pt):
                    raise TppError(f'{at(k)}: {pt[:60]!r} is not a proof: a proof is NAME(ARG, ...)')
                t = Terms(pt, at(k))
                e['proof'] = t.proof()
                t.end()
                k += 1
            for e in rows:
                d['entries'].append({key: e[key] for key in THEOREM if key in e})
        else:
            raise TppError(f'{at(k)}: {no_line(line)} is no line of T++')
    back = dumps(d)
    if back != text:
        a, b = text.split('\n'), back.split('\n')
        n = next(i for i in range(min(len(a), len(b)) + 1) if i >= min(len(a), len(b)) or a[i] != b[i])
        raise TppError(f'{at(n)}: not written as T++ writes it: {(a[n] if n < len(a) else "")[:60]!r}, where T++ '
                       f'writes {(b[n] if n < len(b) else "")[:60]!r}')
    return d


def no_line(line):
    """what a line of no form is, in a message: a line of JSON (data `dumps` cannot write) by its keys"""
    try:
        v = json.loads(line)
    except ValueError:
        return repr(line[:60])
    return ('a line of JSON, keys ' + ', '.join(v) + ',') if isinstance(v, dict) else 'a line of JSON'


def doc_text(line, indent, where):
    s = line[len(indent):]
    if s == '--':
        return ''
    if not s.startswith('-- '):
        raise TppError(f'{where}: a doc line is `-- text` or `--`')
    return text_of(s[3:], where)


def text_of(t, where):
    """a text of a doc, a section or a title, refused where it holds a character with no writing here"""
    for c in t:
        if not plain(c):
            raise TppError(f'{where}: the character U+{ord(c):04X} ({unicodedata.category(c)}) has no writing in a '
                           'text of T++: no control or format character, and no line or paragraph separator')
    return t


def read_row(line, where):
    m = re.match(r"^  \(([^()]*)\): (.*)$", line)
    if not m or not IDENT.match(m.group(1)):
        raise TppError(f'{where}: a row is `(NAME): ...`')
    head, sep, tie = m.group(2).rpartition(' : ')
    e = {'name': m.group(1), 'vars': []}
    if sep:
        parts = [p.strip() for p in head.split(',')]
        i = 0
        while i < len(parts) and IDENT.match(parts[i]):
            i += 1
        if i < len(parts) and parts[i].endswith(' in Word'):
            if not IDENT.match(parts[i][:-len(' in Word')]):
                raise TppError(f'{where}: {parts[i][:-len(" in Word")]!r} cannot be a variable: a variable is a name')
            e['vars'] = parts[:i] + [parts[i][:-len(' in Word')]]
            parts = parts[i + 1:]
        elif i:
            raise TppError(f'{where}: variables are declared `u, v in Word`')
        if parts:
            for q in parts:
                if ' ~ ' not in q:
                    raise TppError(f'{where}: {q!r} is not a premise: a premise is a tie, two words `P ~ Q`')
            prem = []
            t = Terms(', '.join(parts), where)
            prem.append(t.tie())
            while t.peek() == ',':
                t.take(',')
                prem.append(t.tie())
            t.end()
            e['premises'] = prem
    t = Terms(tie if sep else m.group(2), where)
    e['lhs'], e['rhs'] = t.tie()
    t.end()
    return e


def load(path, shown=None):
    return loads(open(path, encoding='utf-8').read(), shown or path)


def load_kernel(path, shown=None):
    """the tree's law and the modules in order: modules/kernel.tpp"""
    text = open(path, encoding='utf-8').read()
    lines = text.split('\n')
    where = shown or path
    if (len(lines) != 5 or lines[0] != FORMAT or lines[1] != 'kernel' or not lines[2].startswith('law ')
            or not lines[3].startswith('order ') or lines[4] != ''):
        raise TppError(f'{where}: `{FORMAT}`, `kernel`, `law NAME` and `order A, B, ...`, one a line')
    law = lines[2][4:]
    order = [m.strip() for m in lines[3][6:].split(',')]
    if dumps_kernel(law, order) != text:
        raise TppError(f'{where}: not written as T++ writes it')
    return law, order


# ---- the LaTeX form: every source printed in LaTeX, with the article's `\tri` and `\tie`, and read back. A text of the
# LaTeX form is read only when it is what `tex` writes from its reading, so the LaTeX of a source has one writing too,
# and `loads_tex(tex(d)) == d` for every module `d` that T++ writes.

TEX_FORMAT = '% T++ 0.1'
TEX_ESC = {'\\': '\\textbackslash{}', '{': '\\{', '}': '\\}', '$': '\\$', '&': '\\&', '#': '\\#',
           '^': '\\textasciicircum{}', '_': '\\_', '%': '\\%', '~': '\\textasciitilde{}'}


def tex_text(t):
    """a text of a doc, a section or a title, its LaTeX's special characters escaped"""
    return ''.join(TEX_ESC.get(c, c) for c in t)


def tex_name(n):
    return n.replace('_', '\\_')


def tex_word(w):
    """a word: a name, `_` as `\\_`, the act as `\\tri{a}{b}{c}`"""
    if isinstance(w, list):
        return '\\tri{' + '}{'.join(tex_word(a) for a in w[1:]) + '}'
    return tex_name(w)


def tex_proof(p):
    """a proof: `\\tp{NAME}(ARG,\\ ARG)`, an argument a word, a proof or a numeral"""
    return _tex_proof(p, {})


def _tex_proof(p, seen):
    # tex_proof, with `is_proof(a) and not is_word(a)` read once for each subterm: `seen` holds it by the subterm's
    # identity for the length of one call, in which the data is neither changed nor freed, so each subterm is read in
    # one pass and not again at every level above it
    return ('\\tp{' + tex_name(p[0]) + '}(' + ',\\ '.join(
        str(a) if type(a) is int else _tex_proof(a, seen) if _proof_not_word(a, seen) else tex_word(a)
        for a in p[1:]) + ')')


def _proof_not_word(a, seen):
    # `is_proof(a) and not is_word(a)`, its value kept in `seen` by the identity of `a` (each list of `a` is read once)
    k = id(a)
    if k not in seen:
        seen[k] = (a, _is_proof(a, seen) and not _is_word(a, seen))
    return seen[k][1]


def _is_word(w, seen):
    # is_word, each list read once: its value kept in `seen` under ('w', the identity of the list)
    if not isinstance(w, list):
        return name(w)
    k = ('w', id(w))
    if k not in seen:
        seen[k] = (w, len(w) == 4 and w[0] == 'tri' and all(_is_word(a, seen) for a in w[1:]))
    return seen[k][1]


def _is_proof(p, seen):
    # is_proof, each list read once: its value kept in `seen` under ('p', the identity of the list)
    if not isinstance(p, list):
        return False
    k = ('p', id(p))
    if k not in seen:
        seen[k] = (p, len(p) >= 1 and name(p[0]) and p[0] != 'tri'
                   and all(_is_word(a, seen) or _is_proof(a, seen) or (type(a) is int and a >= 0) for a in p[1:]))
    return seen[k][1]


def tex_row(e):
    head = []
    if e['vars']:
        head.append(','.join(tex_name(v) for v in e['vars']) + '\\in\\Word')
    head += [tex_word(a) + ' \\tie ' + tex_word(b) for a, b in e.get('premises', [])]
    tie = tex_word(e['lhs']) + ' \\tie ' + tex_word(e['rhs'])
    return '  \\tit{' + tex_name(e['name']) + '}{' + (',\\ '.join(head) + ' \\colon ' if head else '') + tie + '}'


def tex(d):
    """the LaTeX of a module's data, which `loads_tex` reads back; data T++ has no writing for has none here either"""
    text = dumps(d)
    if any(line.startswith('{') for line in text.split('\n')):
        raise TppError(f'module {d.get("module")!r}: data with no writing in T++ has no LaTeX form')
    o = [TEX_FORMAT, '\\begin{tmodule}{' + tex_name(d['module']) + '}{' + ', '.join(tex_name(m) for m in d['imports'])
         + '}']
    o += ['\\tdoc{' + tex_text(t) + '}' for t in d['doc'].split('\n')]
    item, head = [], []

    def close():
        if item or head:
            o.append('')
            lab = head[0] if head else {}
            o.append('\\begin{tties}' + ('[' + tex_text(lab['title']) + ']' if 'title' in lab else '')
                     + '{' + lab.get('item', '') + '}')
            head.clear()
            for e in item:
                if 'doc' in e:
                    o.extend('  \\tdoc{' + tex_text(t) + '}' for t in e['doc'][1:-1].split('\n'))
                o.append(tex_row(e))
            o.append('\\end{tties}')
            o.append('\\begin{tproof}')
            o.extend('  \\pit{' + tex_name(e['name']) + '}{' + tex_proof(e['proof']) + '}' for e in item)
            o.append('\\end{tproof}')
            item.clear()

    for e in d['entries']:
        if 'name' in e:
            item.append(e)
            continue
        close()
        if 'item' in e:
            head.append(e)
            continue
        o.append('')
        if 'section' in e:
            o.append('\\tsection{' + tex_text(e['section']) + '}')
        elif 'horn' in e:
            o.append('\\thorn{' + tex_name(e['horn']) + '}')
        else:
            o.append('\\tframe{' + tex_name(e['frame']) + '}{' + '}{'.join(tex_word(w) for w in e['letters']) + '}')
            o.extend('  \\timage{' + tex_name(k) + '}{' + tex_name(v) + '}' for k, v in e['images'].items())
    close()
    o.append('\\end{tmodule}')
    return '\n'.join(o) + '\n'


TEX_TOKEN = re.compile(r"\\tri|\\tp|\\_|[A-Za-z0-9']+|,\\ |[{}(),]|\s+|.")
TEX_NAME = re.compile(r"[A-Za-z0-9']+")   # the letters, digits and primes of a name, read with fullmatch


class TexTerms:
    """the tokens of a word or a proof in the LaTeX form, read left to right; a name is its letters, digits, primes and
    escaped underscores, `\\_` alone the hole"""

    def __init__(self, text, where):
        self.where, self.toks, self.i = where, [], 0
        raw = TEX_TOKEN.findall(text)
        k = 0
        while k < len(raw):
            t = raw[k]
            if t == '\\_' or TEX_NAME.fullmatch(t):
                n = ''
                while k < len(raw) and (raw[k] == '\\_' or TEX_NAME.fullmatch(raw[k])):
                    n += '_' if raw[k] == '\\_' else raw[k]
                    k += 1
                self.toks.append(('name', n))
                continue
            self.toks.append(('sym', t))
            k += 1

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else (None, None)

    def take(self, kind, val=None):
        k, v = self.peek()
        if k != kind or (val is not None and v != val):
            raise TppError(f'{self.where}: {val or kind} expected, not {v or "the end"!r}')
        self.i += 1
        return v

    def word(self):
        if self.peek() == ('sym', '\\tri'):
            self.take('sym', '\\tri')
            w = ['tri']
            for _ in range(3):
                self.take('sym', '{')
                w.append(self.word())
                self.take('sym', '}')
            return w
        n = self.take('name')
        if not IDENT.match(n):
            raise TppError(f'{self.where}: {n!r} is not a name')
        return n

    def proof(self):
        self.take('sym', '\\tp')
        self.take('sym', '{')
        out = [self.take('name')]
        self.take('sym', '}')
        self.take('sym', '(')
        while self.peek() != ('sym', ')'):
            if len(out) > 1:
                self.take('sym', ',\\ ')
            k, v = self.peek()
            if k == 'name' and v.isdigit():
                self.take('name')
                out.append(int(v))
            elif (k, v) == ('sym', '\\tp'):
                out.append(self.proof())
            else:
                out.append(self.word())
        self.take('sym', ')')
        return out

    def end(self):
        if self.i != len(self.toks):
            raise TppError(f'{self.where}: {"".join(v for _, v in self.toks[self.i:])[:60]!r} after the end of the term')


def untex(t, where):
    """a text of the LaTeX form back to its characters"""
    back = {v: k for k, v in TEX_ESC.items()}
    out, i = [], 0
    while i < len(t):
        hit = next((v for v in back if t.startswith(v, i)), None) if t[i] == '\\' else None
        if hit:
            out.append(back[hit])
            i += len(hit)
        elif t[i] in TEX_ESC:
            raise TppError(f'{where}: {t[i]!r} unescaped in a text of the LaTeX form')
        else:
            out.append(t[i])
            i += 1
    return text_of(''.join(out), where)


def braced(line, macro, n, where):
    """the arguments of `\\macro{..}...{..}` filling a line, braces nested"""
    if not line.startswith(macro):
        raise TppError(f'{where}: {macro} expected')
    args, i = [], len(macro)
    for _ in range(n):
        if i >= len(line) or line[i] != '{':
            raise TppError(f'{where}: {macro} takes {n} arguments in braces')
        depth, j = 0, i
        while j < len(line):
            c = line[j]
            if c == '\\' and j + 1 < len(line):
                j += 2
                continue
            depth += {'{': 1, '}': -1}.get(c, 0)
            if depth == 0:
                break
            j += 1
        if depth:
            raise TppError(f'{where}: an argument of {macro} is not closed')
        args.append(line[i + 1:j])
        i = j + 1
    if i != len(line):
        raise TppError(f'{where}: {line[i:i + 40]!r} after {macro}')
    return args


def loads_tex(text, path='<tex>'):
    """the data of a module from its LaTeX form; a text not written as `tex` writes it is refused"""
    lines = text.split('\n')
    if lines[-1] != '':
        raise TppError(f'{path}: the text does not end with a line break')
    lines.pop()
    at = lambda k: f'{path}:{k + 1}'
    if not lines or lines[0] != TEX_FORMAT:
        raise TppError(f'{at(0)}: the format line {TEX_FORMAT!r} is missing')
    if len(lines) < 3 or lines[-1] != '\\end{tmodule}':
        raise TppError(f'{at(len(lines) - 1)}: the module ends with \\end{{tmodule}}')
    m, uses = braced(lines[1], '\\begin{tmodule}', 2, at(1))
    d = {'module': m.replace('\\_', '_'), 'imports': [u.strip().replace('\\_', '_') for u in uses.split(',')]
         if uses else [], 'doc': '', 'entries': []}
    k, doc = 2, []
    while k < len(lines) and lines[k].startswith('\\tdoc{'):
        doc.append(untex(braced(lines[k], '\\tdoc', 1, at(k))[0], at(k)))
        k += 1
    d['doc'] = '\n'.join(doc)
    end = len(lines) - 1
    while k < end:
        if lines[k] != '':
            raise TppError(f'{at(k)}: a blank line before each element')
        k += 1
        line = lines[k] if k < end else ''
        if line.startswith('\\tsection{'):
            d['entries'].append({'section': untex(braced(line, '\\tsection', 1, at(k))[0], at(k))})
            k += 1
        elif line.startswith('\\thorn{'):
            d['entries'].append({'horn': braced(line, '\\thorn', 1, at(k))[0].replace('\\_', '_')})
            k += 1
        elif line.startswith('\\tframe{'):
            a = braced(line, '\\tframe', 4, at(k))
            letters = []
            for w in a[1:]:
                t = TexTerms(w, at(k))
                letters.append(t.word())
                t.end()
            images = {}
            k += 1
            while k < end and lines[k].startswith('  \\timage{'):
                r, thm = braced(lines[k][2:], '\\timage', 2, at(k))
                images[r.replace('\\_', '_')] = thm.replace('\\_', '_')
                k += 1
            d['entries'].append({'frame': a[0].replace('\\_', '_'), 'letters': letters, 'images': images})
        elif line.startswith('\\begin{tties}'):
            rest = line[len('\\begin{tties}'):]
            title = None
            if rest.startswith('['):
                title, _, rest = rest[1:].partition(']')
                title = untex(title, at(k))
            lab = braced(rest, '', 1, at(k))[0]
            if lab:
                d['entries'].append({'item': lab, **({'title': title} if title is not None else {})})
            k += 1
            rows = []
            while k < end and lines[k].startswith('  '):
                rdoc = []
                while k < end and lines[k].startswith('  \\tdoc{'):
                    rdoc.append(untex(braced(lines[k][2:], '\\tdoc', 1, at(k))[0], at(k)))
                    k += 1
                name, body = braced(lines[k][2:], '\\tit', 2, at(k))
                head, sep, tie = body.rpartition(' \\colon ')
                e = {'name': name.replace('\\_', '_'), 'vars': []}
                if rdoc:
                    e['doc'] = ' ' + '\n'.join(rdoc) + ' '
                parts = head.split(',\\ ') if sep else []
                if parts and parts[0].endswith('\\in\\Word'):
                    e['vars'] = [v.replace('\\_', '_') for v in parts.pop(0)[:-len('\\in\\Word')].split(',')]
                prem = []
                for q in parts:
                    a, s2, b = q.partition(' \\tie ')
                    ta, tb = TexTerms(a, at(k)), TexTerms(b, at(k))
                    prem.append([ta.word(), tb.word()])
                    ta.end()
                    tb.end()
                if prem:
                    e['premises'] = prem
                a, _, b = tie.partition(' \\tie ')
                ta, tb = TexTerms(a, at(k)), TexTerms(b, at(k))
                e['lhs'], e['rhs'] = ta.word(), tb.word()
                ta.end()
                tb.end()
                rows.append(e)
                k += 1
            if k >= end or lines[k] != '\\end{tties}' or lines[k + 1] != '\\begin{tproof}':
                raise TppError(f'{at(k)}: \\end{{tties}}, then the proofs in \\begin{{tproof}}')
            k += 2
            for e in rows:
                name, pt = braced(lines[k][2:], '\\pit', 2, at(k)) if lines[k].startswith('  ') else ('', '')
                if name.replace('\\_', '_') != e['name']:
                    raise TppError(f'{at(k)}: the proof of {e["name"]}, in the order of the rows')
                t = TexTerms(pt, at(k))
                e['proof'] = t.proof()
                t.end()
                k += 1
            if k >= end or lines[k] != '\\end{tproof}':
                raise TppError(f'{at(k)}: \\end{{tproof}} after the proofs')
            k += 1
            for e in rows:
                d['entries'].append({key: e[key] for key in THEOREM if key in e})
        else:
            raise TppError(f'{at(k)}: {line[:60]!r} is no line of the LaTeX form')
    try:
        back = tex(d)
    except TppError as e:
        raise TppError(f'{path}: {e}')
    if back != text:
        a, b = text.split('\n'), back.split('\n')
        n = next(i for i in range(min(len(a), len(b)) + 1) if i >= min(len(a), len(b)) or a[i] != b[i])
        raise TppError(f'{at(n)}: not written as the LaTeX form writes it: {(a[n] if n < len(a) else "")[:60]!r}, '
                       f'where it writes {(b[n] if n < len(b) else "")[:60]!r}')
    return d


def main(argv):
    """`--tex FILE.tpp`: the LaTeX form of a source; `--untex FILE.tex`: the source of a LaTeX form. Each prints to the
    standard output and reads nothing but its file."""
    try:
        if argv[:1] == ['--tex'] and len(argv) == 2:
            print(tex(load(argv[1])), end='')
        elif argv[:1] == ['--untex'] and len(argv) == 2:
            print(dumps(loads_tex(open(argv[1], encoding='utf-8').read(), argv[1])), end='')
        else:
            print('usage: python3 -I tpp.py --tex FILE.tpp | --untex FILE.tex')
            return 2
    except TppError as e:
        print(f'FAIL tpp: {e}')
        return 1
    return 0


if __name__ == '__main__':
    import sys
    sys.exit(main(sys.argv[1:]))
