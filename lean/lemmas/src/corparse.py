"""Parse a generated file of corollaries (as gen_cor.py, gen_orbit.py and gen_closure.py write them): its header up
to the first theorem, and each theorem as (name, include list, doc, binders, statement, body). Shared by the
generators of the corollaries."""
import re

ORDER = ['tri', 'F', 'B', 'T', 'K', 'carry', 'pullF', 'pullB', 'eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT',
         'meet', 'nest']
LINES = {'eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT'}

def signature(src):
    """the section variables of a corollary file, in order, and its lines (a name of a letter and three of F, B, T)"""
    global ORDER, LINES
    sect = src.split('section TriStar', 1)[1].split('\ninclude', 1)[0].split('\n/--', 1)[0]
    names = []
    for m in re.finditer(r'\(([^():]*?) :', sect):
        names += m.group(1).split()
    ORDER = [n for n in names if n != 'Word']
    LINES = {n for n in ORDER if re.fullmatch(r'[a-z][FBT]{3}', n)}
    return ORDER, LINES

def used(text):
    return [v for v in ORDER if re.search(r'(?<![\w.@])' + v + r'(?![\w\'])', text)]

def used_c(text):
    """the section variables a text names, with those their types name (Lean includes them too)"""
    s = set(used(text))
    if s & ({'carry', 'pullF', 'pullB', 'nest'} | LINES): s.add('tri')
    if s & LINES: s |= {'F', 'B', 'T'}
    if s & ({'carry', 'pullF', 'pullB', 'nest', 'meet'} | LINES): s.add('K')
    return [v for v in ORDER if v in s]

BLOCK = re.compile(r'(?:^include ([^\n]*) in\n)?(?:^/--((?:(?!-/).)*?)-/\n)?^theorem (\S+) (.*?) :\n    (.*?) :=\n  (.*?)\n\n',
                   re.S | re.M)

def parse(path):
    src = open(path, encoding='utf-8').read()
    signature(src)
    head = src[:src.index('\ninclude ') + 1]
    out = []
    for m in BLOCK.finditer(src):
        inc, doc, name, binders, stmt, body = m.groups()
        out.append(dict(name=name, include=(inc or '').split(), doc=(doc or '').strip(), binders=binders.strip(),
                        stmt=' '.join(stmt.split()), body=body.strip()))
    return head, out

def args_of(t):
    """the section variables the theorem takes, in order: those its statement and binders name, those included"""
    return used_c(' '.join(t['include']) + ' ' + t['binders'] + ' ' + t['stmt'])

def binder_names(b):
    names = []
    for m in re.finditer(r'[({]([^:(){}]*):', b):
        names += m.group(1).split()
    return names


EXO = '(Base6.exch_of carry pullF pullB meet nest '


def size(body):
    """the length of a proof as the generators compare it: each line read at every word from its tie,
    `(Base6.exch_of carry pullF pullB meet nest e)`, counted as the line's name `e`, so that no choice of a proof turns
    on the spelling of that reading (the choices are those made over the lines at every word)"""
    return len(body) - body.count(EXO) * (len(EXO) + 1)
