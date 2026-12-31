"""The lines of the prelude, word for word: every binder of a file that bears the name of a line of the prelude
(`carry`, `pullF`, `pullB`, the six exchanges, `meet`, `nest`), in any bracket or after a binding word or sign
(`forall`, `fun`, `exists`; `∀`, `λ`, `∃`, `Π`, `Σ`, with or without a space after the sign) with its type written,
however spaced and with or without `«»`, is alone in its group and has that line's type as prelude/Prelude.lean writes
it, spaces aside; each file takes at least one of them. The text is read left to right as Lean reads it: an identifier
in `«»` and a character literal are one token each, comments (block comments nested) and string literals are blanked.
It checks the lines' names and types alone: which other binders a theorem takes (a tie, a rule) it does not read.

  python3 -I lines.py PRELUDE FILE...
"""
import re
import sys

NAMES = ['carry', 'pullF', 'pullB', 'eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT', 'meet', 'nest']


def code(t):
    """the text with its comments and string literals blanked, read left to right as Lean reads them: an identifier in
    `«»` one token, its name kept; a character literal one token; `--` to the end of the line, `/-` to its matching
    `-/` (nested), a string to its closing quote"""
    out, i, n = [], 0, len(t)
    while i < n:
        if t[i] == '«':
            j = t.find('»', i + 1)
            j = n if j < 0 else j
            out.append(t[i + 1:j]); i = j + 1
        elif t[i] == "'" and (i == 0 or not (t[i - 1].isalnum() or t[i - 1] in "_'!?")) and (
                t.startswith("'", i + 2) or (t[i + 1:i + 2] == '\\' and t.startswith("'", i + 3))):
            i += 3 if t.startswith("'", i + 2) else 4
            out.append(' ')
        elif t.startswith('--', i):
            j = t.find('\n', i)
            i = n if j < 0 else j
            out.append(' ')
        elif t.startswith('/-', i):
            depth, i = 1, i + 2
            while i < n and depth:
                if t.startswith('/-', i): depth, i = depth + 1, i + 2
                elif t.startswith('-/', i): depth, i = depth - 1, i + 2
                else: i += 1
            out.append(' ')
        elif t[i] == '"':
            i += 1
            while i < n and t[i] != '"':
                i += 2 if t[i] == '\\' else 1
            i += 1
            out.append(' ')
        else:
            out.append(t[i]); i += 1
    return ''.join(out)


OPEN, CLOSE = '({[⦃', ')}]⦄'
GROUP = re.compile(r"[({\[⦃]\s*((?:[A-Za-z_][\w']*\s+)*[A-Za-z_][\w']*)\s*:(?!=)")
BARE = re.compile(r"(?:(?<![\w'])(?:forall|fun|exists)\s+|[∀λ∃ΠΣ]\s*)((?:[A-Za-z_][\w']*\s+)*[A-Za-z_][\w']*)\s*:(?!=)")


def binders(text):
    """(names, type) of every binder group `(names : type)`, in any bracket, that holds a name of NAMES, the type read
    to the bracket that closes the group, spaces aside"""
    out = []
    for m in GROUP.finditer(text):
        names = m.group(1).split()
        if not set(names) & set(NAMES):
            continue
        i, depth = m.end(), 1
        while depth:
            c = text[i]
            depth += (c in OPEN) - (c in CLOSE)
            i += 1
        out.append((names, ' '.join(text[m.end():i - 1].split())))
    for m in BARE.finditer(text):
        names = m.group(1).split()
        if not set(names) & set(NAMES):
            continue
        i, depth = m.end(), 0
        while i < len(text) and not (depth == 0 and (text[i] == ',' or text.startswith('=>', i))):
            depth += (text[i] in OPEN) - (text[i] in CLOSE)
            i += 1
        out.append((names, ' '.join(text[m.end():i].split())))
    return out


def main(pre, files):
    want = {ns[0]: ty for ns, ty in binders(code(open(pre, encoding='utf-8').read()))}
    assert sorted(want) == sorted(NAMES), sorted(want)
    bad = 0
    for f in files:
        got = binders(code(open(f, encoding='utf-8').read()))
        if not got:
            print(f'FAIL {f}: no line of the prelude'); bad = 1
        for ns, ty in got:
            if len(ns) > 1:
                print(f'FAIL {f}: the binders {" ".join(ns)} share one type'); bad = 1
            elif ty != want[ns[0]]:
                print(f'FAIL {f}: the binder {ns[0]} is not the line of the prelude'); bad = 1
        if not bad:
            print(f'{f.rsplit("/", 1)[-1]}: {len(got)} binders, each a line of the prelude word for word')
    return bad


if __name__ == '__main__':
    sys.exit(main(sys.argv[1], sys.argv[2:]))
