"""The kernel's shell of four (native/NativeCubeShell.lean) read over a variable sort of words, as
prelude/gen_kernel.py reads the kernel: the signature's two constants that the shell names, the sort `Word` and the act `Word.tri`,
become the parameters `{Word : Type} {tri : Word → Word → Word → Word}` of every theorem, and the import of the
signature (Prelude3) is dropped. Nothing else changes: no statement, no proof, no rule. The script checks that the
shell names no other constant of the signature, so its theorems then depend on no axiom.

Usage: shell_over_var.py NATIVECUBESHELL OUT.lean"""
import re, sys

src, out = sys.argv[1:3]
s = open(src, encoding='utf-8').read()
head = 'namespace Tristar3.CubeShell\n'
var = '\nvariable {Word : Type} {tri : Word → Word → Word → Word}\n'
assert s.count(head) == 1
code = re.sub(r'/-.*?-/', '', s, flags=re.S)
others = set(re.findall(r'\b(Word\.(?!tri\b)\w+|STie|tie_glue_[xyz]|tie_glueM_[xyz]|tie_twistM?_[xyz]|tie_p[bB]+_[xyz]{2})\b', code))
assert not others, others
if s.count(head + var) == 1:
    # native/ writes its files over the variable sort already (native/oversort.py): the reading is the file itself
    assert 'public import Prelude3\n' not in s and not re.search(r'\bWord\.tri\b', code)
else:
    assert s.count('public import Prelude3\n') == 1
    s = s.replace('public import Prelude3\n', '')
    s = re.sub(r'\bWord\.tri\b', 'tri', s)
    s = s.replace(head, head + var, 1)
open(out, 'w', encoding='utf-8').write(s)
