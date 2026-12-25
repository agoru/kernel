"""Write the kernel's modules over a variable sort of words and a variable act, for the readings over the prelude.

The copy of each module of ../ternary/ drops the import of `Prelude3`, writes `tri` for `Word.tri`, and declares
`{Word : Type}` and `{tri : Word -> Word -> Word -> Word}` as variables of the namespace: every theorem then holds for
every sort of words and every act, its rules hypotheses as before, its statement and its chain otherwise the kernel's
byte for byte. The copies are written for the build alone and are not kept in the repository.

Usage: python3 -I gen_kernel.py OUT_DIR
"""
import os, re, sys
src = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ternary')
out = sys.argv[1]
MODS = ['Q6', 'Q6Braid', 'Q6Colour', 'Q6Scale', 'Q6Levels5', 'Q6Cubes', 'Q6Frame5', 'Q6Rows', 'Q6Hub', 'Q6Meet9',
        'Q6Merge', 'Q6Quot', 'Q6Tower', 'Q6Turns']
have = sorted(f[:-5] for f in os.listdir(src) if f.endswith('.lean') and f != 'Prelude3.lean')
if have != sorted(MODS):
    sys.exit(f'gen_kernel.py: the modules of ternary/ are {have}, not the fourteen it reads')
for m in MODS:
    s = open(f'{src}/{m}.lean', encoding='utf-8').read()
    s = s.replace('public import Prelude3\n', '')
    s = re.sub(r'\bWord\.tri\b', 'tri', s)
    assert 'namespace Tristar3\n' in s, m
    s = s.replace('namespace Tristar3\n',
                  'namespace Tristar3\n\nvariable {Word : Type} {tri : Word → Word → Word → Word}\n', 1)
    open(f'{out}/{m}.lean', 'w', encoding='utf-8').write(s)
