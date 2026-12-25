"""Parse the kernel's theorem statements (the modules of ternary/ as prelude/gen_kernel.py writes them over a
variable sort of words) into trees.
A term: ('tri', a, b, c) | letter 'x'/'y'/'z' | variable name."""
import re, glob, os, json, sys

def tokenize(s):
    return re.findall(r"\(|\)|[A-Za-z_][A-Za-z0-9_']*|:|\{|\}|→", s)

def parse_term(toks, i):
    t = toks[i]
    if t == '(':
        if toks[i+1] == 'tri':
            a, i2 = parse_term(toks, i+2)
            b, i3 = parse_term(toks, i2)
            c, i4 = parse_term(toks, i3)
            assert toks[i4] == ')', (toks[i:i4+1])
            return ('tri', a, b, c), i4+1
        a, i2 = parse_term(toks, i+1)
        assert toks[i2] == ')'
        return a, i2+1
    return t, i+1

def parse_tie(s):
    toks = tokenize(s)
    assert toks[0] == 'R', s
    l, i = parse_term(toks, 1)
    r, j = parse_term(toks, i)
    assert j == len(toks), (s, toks[j:])
    return l, r

def split_top(sig):
    """split the signature 'binders : stmt' at the top-level colon"""
    depth = 0
    for k, ch in enumerate(sig):
        if ch in '({[': depth += 1
        elif ch in ')}]': depth -= 1
        elif ch == ':' and depth == 0: return sig[:k], sig[k+1:]
    raise ValueError(sig)

def binders(b):
    out = []
    for m in re.finditer(r'([({])([^(){}]*?|[^{}]*?)\s*:\s*(.*?)([)}])(?=\s*[({]|\s*$)', b.strip()):
        names = m.group(2).split()
        for n in names: out.append((m.group(1), n, m.group(3).strip()))
    return out

def load(d):
    th = {}
    for f in sorted(glob.glob(d + '/Q6*.lean')):
        src = re.sub(r'/-.*?-/', '', open(f).read(), flags=re.S)
        for m in re.finditer(r'^theorem (\S+)(.*?):=', src, re.S | re.M):
            name, sig = m.group(1), ' '.join(m.group(2).split())
            b, st = split_top(sig)
            th[name] = dict(file=os.path.basename(f)[:-5], binders=b.strip(), stmt=st.strip())
    return th

if __name__ == '__main__':
    th = load(sys.argv[1])
    print(len(th))
    for n in sys.argv[2:]: print(n, th[n])
