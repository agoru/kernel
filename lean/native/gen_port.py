"""Writes the modules of `port/`: `NativeShellFold.lean`, `NativeShellWalk.lean`, `NativeEmerge.lean` and
`NativeShellLaw.lean`, and the axiom check of their theorems, `AxiomsPort.lean`. Each module is written by its generator
in `port/` (`gen_shell.py`, with its emitter `port/eng.py`; `gen_emerge.py` and `gen_shelllaw.py`, which read the
kernel's includes and write their terms by hand, the second reading also the block of `NativeCubeShell.lean`, which
`gencarry.py` writes), run here from its source with `eng` set to that file: no bytecode is read or written, and nothing
is looked up on a path. Every chain is found by `eng.py` and checked by Lean; these scripts prove nothing.

    python3 -I -B native/gen_port.py [--check]      --check compares instead of writing
"""
import os
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
_OV = os.path.join(HERE, 'oversort.py'); OV = {}
exec(compile(open(_OV, encoding='utf-8').read(), _OV, 'exec'), OV)
PORT = os.path.join(HERE, 'port')


def load(name, **extra):
    """the script `port/<name>.py`, run from its source in a module of its own"""
    path = os.path.join(PORT, name + '.py')
    mod = types.ModuleType(name)
    mod.__file__ = path
    mod.__dict__.update(extra)
    exec(compile(open(path, encoding='utf-8').read(), path, 'exec'), mod.__dict__)
    return mod


def main():
    files, names = {}, []
    sys.modules['eng'] = load('eng')
    shell = load('gen_shell', KERNEL=os.path.join(HERE, '..', 'ternary'))
    files.update(shell.TEXTS)
    names += shell.NAMES
    emerge = load('gen_emerge', KERNEL=os.path.join(HERE, '..', 'ternary'))
    files['NativeEmerge.lean'] = emerge.TEXT
    names += emerge.NAMES
    shelllaw = load('gen_shelllaw', KERNEL=os.path.join(HERE, '..', 'ternary'), NATIVE=HERE)
    files['NativeShellLaw.lean'] = shelllaw.TEXT
    names += shelllaw.NAMES
    bad = 0
    files['AxiomsPort.lean'] = ("module\n\n" + "".join(f"import all {m[:-5]}\n" for m in files) + "open Tristar3\n"
                                + "".join(f"#print axioms {n}\n" for n in names))
    for f, text in files.items():
        path = os.path.join(HERE, f)
        text = OV['over_var'](text)
        if '--check' in sys.argv:
            if not os.path.exists(path) or open(path, encoding='utf-8').read() != text:
                print('DIFFERS', f)
                bad = 1
        else:
            open(path, 'w', encoding='utf-8').write(text)
    print(f"{len(names)} theorems in {len(files) - 1} files" + ('' if not bad else ' (check failed)'))
    sys.exit(bad)


if __name__ == '__main__':
    main()
