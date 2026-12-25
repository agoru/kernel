"""A file of native/ over a variable sort of words and a variable act, as prelude/gen_kernel.py reads the kernel: the
import of the kernel's word (Prelude3) is dropped, `tri` is written for `Word.tri`, and `{Word : Type}` and
`{tri : Word → Word → Word → Word}` are declared as variables of its first namespace. Every theorem then holds for every
sort of words and every act, its rules hypotheses as before; no inductive type is read. Lean builds the files on the
kernel's modules written over the same variables (prelude/check.sh writes them into WORK/prelude). A file that is not
`module` and `prelude` (the axioms' commands) is left as it is."""
import re

VARS = 'variable {Word : Type} {tri : Word → Word → Word → Word}\n'


def over_var(text):
    if not text.startswith('module\n\nprelude\n'):
        return text
    text = text.replace('public import Prelude3\n', '')
    text = re.sub(r'\bWord\.tri\b', 'tri', text)
    assert not re.search(r'\bWord\.\w', re.sub(r'/-.*?-/', '', text, flags=re.S)), 'a constant of the word other than tri'
    m = re.search(r'^namespace Tristar3(?:\.\w+)?\n', text, re.M)
    assert m, 'no namespace Tristar3'
    return text[:m.end()] + '\n' + VARS + text[m.end():]
