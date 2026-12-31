"""Write the kernel's modules for the readings over the prelude, beside the prelude's files.

Each module of ../ternary/ is already over a variable sort of words and a variable act: it declares `{Word : Type}` and
`{tri : Word -> Word -> Word -> Word}` as variables of the namespace, and `Prelude3`, which it imports, declares nothing.
The copy of each drops that import and is otherwise the kernel's file byte for byte. The copies are written for the
build alone and are not kept in the repository.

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
    assert s.count('public import Prelude3\n') <= 1, m
    s = s.replace('public import Prelude3\n', '')
    assert not re.search(r'\bWord\.tri\b', s), m
    assert s.count('namespace Tristar3\n\nvariable {Word : Type} {tri : Word → Word → Word → Word}\n') == 1, m
    open(f'{out}/{m}.lean', 'w', encoding='utf-8').write(s)
