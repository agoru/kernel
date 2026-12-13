"""The encoding of the words is neutral: a control.

    python3 -I lean/neutral.py [WORK]

The kernel's words (`ternary/Tri3.lean`, `letters/Letters3.lean`) are written in Church form,
`Word := forall X, X -> X -> X -> (X -> X -> X -> X) -> X`, with the three letters and the ternary act as
lambda terms. That form is a means of writing and must add nothing: no axiom (the build checks it) and no theory.
The Church form must stand exactly once in each of the two files, written as they write it, and no other file of these
folders may declare the word or its four names: otherwise the control fails, since the reading could not be made.
This control checks the second part. It compiles every file of `ternary/` and `letters/`, in the order of their
imports, in a scratch copy, under two other readings of the word, each with the same four names:

- `sig`: the word as a bare signature, `Word : Type`, `Word.A Word.B Word.C : Word`,
  `Word.tri : Word -> Word -> Word -> Word`, declared as axioms in the scratch copy only;
- `ind`: the word as an inductive type with these four constructors, whose recursor Lean generates and no
  declaration names.

A declaration that compiles under `sig` uses nothing of the Church form but the types of its four names: no fold
(a word applied to a carrier), no unfolding, no freeness. A declaration that fails is dropped from the scratch copy,
with every declaration that then fails in turn, and the files are compiled again until each compiles. The control
prints, per file, the theorems kept under each reading, and lists the declarations dropped. It fails (exit 1) when
any declaration is dropped.

Lean 4.35.0: ~/.lean/lean-4.35.0-linux/bin if present, else `lean` on PATH. Nothing in `lean/` is changed.
"""
import os, re, shutil, subprocess, sys

D = os.path.dirname(os.path.abspath(__file__))
W = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else '/tmp/kernel-lean-neutral')
LEAN = (os.path.expanduser('~/.lean/lean-4.35.0-linux/bin/lean')
        if os.path.exists(os.path.expanduser('~/.lean/lean-4.35.0-linux/bin/lean')) else shutil.which('lean') or 'lean')
FOLDERS = ['ternary', 'letters']

CHURCH = re.compile(r'^def Word : Type 1 :=.*?\nnoncomputable def Word\.tri [^\n]*(?:\n  [^\n]*)*', re.S | re.M)
READINGS = {
    'sig': ('axiom Word : Type\n\naxiom Word.A : Word\n\naxiom Word.B : Word\n\naxiom Word.C : Word\n\n'
            'axiom Word.tri : Word → Word → Word → Word'),
    'ind': 'inductive Word : Type\n  | A | B | C\n  | tri : Word → Word → Word → Word',
}
WORDS = {'ternary/Tri3', 'letters/Letters3'}   # the two files that write the Church form of the word, once each
DECLWORD = re.compile(r'^(?:\S+\s+)*(?:def|abbrev|axiom|inductive|structure|opaque)\s+Word(?:\.(?:A|B|C|tri))?\b', re.M)
START = re.compile(r'^(?:theorem|def|noncomputable|private|protected|abbrev|instance|example|axiom|inductive|'
                   r'structure|#print|#check|namespace|end|section|open|variable|set_option|universe|@\[|/-)')
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|def|abbrev)\s+(\S+)')


def imports(path):
    return re.findall(r'^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)', open(path).read(), re.M)


def order(folder):
    names = sorted(f[:-5] for f in os.listdir(os.path.join(D, folder)) if f.endswith('.lean'))
    done, out = set(), []
    def visit(n):
        if n in done:
            return
        for m in imports(os.path.join(D, folder, n + '.lean')):
            visit(m)
        done.add(n); out.append(n)
    for n in names:
        visit(n)
    return out


def blocks(text):
    """Split a file into top-level blocks: a block starts at a line with no indentation that opens a declaration,
    a command or a comment; a doc comment `/-- -/` belongs to the declaration after it."""
    lines = text.split('\n')
    out, cur, in_comment, doc_open = [], [], 0, False
    for ln in lines:
        starts = in_comment == 0 and bool(START.match(ln))
        if starts and not doc_open:
            if cur:
                out.append(cur)
            cur = []
        if starts and doc_open and DECL.match(ln):
            doc_open = False
        cur.append(ln)
        if in_comment == 0 and ln.startswith('/--'):
            doc_open = True
        in_comment += ln.count('/-') - ln.count('-/')
        in_comment = max(in_comment, 0)
    if cur:
        out.append(cur)
    return out


def decl_name(block):
    for ln in block:
        m = DECL.match(ln)
        if m:
            return m.group(1), m.group(2)
    return None, None


def compile_reading(reading, work):
    report, dropped = {}, {}
    for folder in FOLDERS:
        out_dir = os.path.join(work, reading, folder)
        os.makedirs(out_dir, exist_ok=True)
        for n in order(folder):
            src = open(os.path.join(D, folder, n + '.lean')).read()
            found = len(CHURCH.findall(src))
            want = 1 if f'{folder}/{n}' in WORDS else 0
            if found != want or (want == 0 and DECLWORD.search(src)):
                sys.exit(f'NOT NEUTRAL: the Church form of the word is not found exactly {want} times in {folder}/{n} '
                         f'(found {found}), or another file declares the word: the reading cannot be made')
            if want:
                src = CHURCH.sub(READINGS[reading], src, count=1)
            bl = blocks(src)
            removed = set()
            for _ in range(60):
                text = '\n'.join('\n'.join(b) for i, b in enumerate(bl) if i not in removed) + '\n'
                path = os.path.join(out_dir, n + '.lean')
                open(path, 'w').write(text)
                p = subprocess.run([LEAN, '-o', os.path.join(out_dir, n + '.olean'), n + '.lean'], cwd=out_dir,
                                   env=dict(os.environ, LEAN_PATH=out_dir), capture_output=True, text=True)
                if p.returncode == 0:
                    break
                kept = [i for i in range(len(bl)) if i not in removed]
                starts, line = [], 1
                for i in kept:
                    starts.append((line, i)); line += len(bl[i])
                bad = set()
                for m in re.finditer(r'^' + re.escape(n) + r'\.lean:(\d+):\d+: error', p.stdout + p.stderr, re.M):
                    ln = int(m.group(1))
                    hit = [i for (s, i) in starts if s <= ln]
                    if hit:
                        bad.add(hit[-1])
                if not bad:
                    sys.exit(f'{reading} {folder}/{n}: Lean failed with no error mapped to a block:\n'
                             + (p.stdout + p.stderr)[-2000:])
                removed |= bad
            else:
                sys.exit(f'{reading} {folder}/{n}: no fixed point')
            orig = [decl_name(b) for b in bl]
            thm_all = [nm for (k, nm) in orig if k == 'theorem']
            thm_gone = [orig[i][1] for i in sorted(removed) if orig[i][0] == 'theorem']
            other_gone = [orig[i][1] for i in sorted(removed) if orig[i][0] in ('def', 'abbrev')]
            report[f'{folder}/{n}'] = (len(thm_all), len(thm_all) - len(thm_gone))
            if thm_gone or other_gone:
                dropped[f'{folder}/{n}'] = (thm_gone, other_gone)
    return report, dropped


def main():
    if not (os.path.exists(LEAN) or shutil.which(LEAN)):
        sys.exit('no Lean 4.35.0: neither in ~/.lean/lean-4.35.0-linux nor on PATH')
    shutil.rmtree(W, ignore_errors=True)
    res = {r: compile_reading(r, W) for r in READINGS}
    files = list(res['sig'][0])
    print(f'{"file":22} {"theorems":>8} {"sig":>5} {"ind":>5}')
    tot = [0, 0, 0]
    for f in files:
        t, s = res['sig'][0][f]
        _, i = res['ind'][0][f]
        tot[0] += t; tot[1] += s; tot[2] += i
        print(f'{f:22} {t:8} {s:5} {i:5}')
    print(f'{"total":22} {tot[0]:8} {tot[1]:5} {tot[2]:5}')
    fail = False
    for r in READINGS:
        for f, (thms, defs) in res[r][1].items():
            print(f'{r} {f}: dropped theorems {", ".join(thms) or "-"}; dropped definitions {", ".join(defs) or "-"}')
            fail = True
            print(f'  NOT NEUTRAL: {", ".join(thms + defs)}')
    if res['sig'][1] != res['ind'][1]:
        print('the two readings drop different declarations')
        fail = True
    print('FAIL' if fail else 'NEUTRAL: every declaration compiles over the bare signature and over the inductive word')
    sys.exit(1 if fail else 0)


if __name__ == '__main__':
    main()
