"""The statements of the folders ternary/, prelude/, native/, lemmas/ and results/, pinned: for each folder, the number
of its theorems and definitions and the sha256 of their rows, sorted by their bytes. A row is what `#scanRows`
(axioms/ScanRows.lean) prints for a constant: `ROW module|name`, then its binders in order (`name|k|type`) and its
statement, as Lean prints them. A theorem dropped, added, renamed, moved to another module, or stated with other
binders or another statement changes its folder's line; a proof does not. The theorems of restated/ have a pin of
their own, restated/statements.sha256 (restated/same_restated.py).

    python3 -I statements.py PIN LEAN SCAN...          the check
    python3 -I statements.py --write PIN LEAN SCAN...  PIN written from the scans, then the check

LEAN is this folder: a module belongs to the folder whose .lean file has its name (the kernel's fourteen modules are read
in the copies over a variable sort that prelude/check.sh builds, byte for byte the files of ternary/ less one import, so
they count for ternary/). Each SCAN is the output of `#scanRows` over built modules. PIN holds one line per folder,
`folder<TAB>count<TAB>sha256`. Prints one line and exits 0 when every folder's rows are those of PIN, else a line
`FAIL ...` for each folder whose rows are not.
"""
import hashlib
import os
import sys

FOLDERS = ('ternary', 'prelude', 'native', 'lemmas', 'results')


def main(argv):
    write = argv[:1] == ['--write']
    if write:
        argv = argv[1:]
    pin, lean, scans = argv[0], argv[1], argv[2:]
    owner = {}
    for folder in FOLDERS:
        for f in os.listdir(os.path.join(lean, folder)):
            if f.endswith('.lean'):
                owner.setdefault(f[:-len('.lean')], []).append(folder)
    clash = sorted(m for m, fs in owner.items() if len(fs) > 1)
    if clash:
        print(f'FAIL the statements: the modules {clash} have a file in two folders')
        return 1
    rows = {folder: [] for folder in FOLDERS}
    other = 0
    for scan in scans:
        for line in open(scan, encoding='utf-8').read().split('\n'):
            if not line.startswith('ROW '):
                continue
            module = line[len('ROW '):].split('|', 1)[0]
            if module in owner:
                rows[owner[module][0]].append(line)
            else:
                other += 1
    got = {}
    for folder in FOLDERS:
        rs = sorted(rows[folder])
        got[folder] = (len(rs), hashlib.sha256('\n'.join(rs).encode('utf-8')).hexdigest())
    if write:
        with open(pin, 'w', encoding='utf-8') as fh:
            for folder in FOLDERS:
                fh.write(f'{folder}\t{got[folder][0]}\t{got[folder][1]}\n')
    want = {}
    for line in open(pin, encoding='utf-8').read().split('\n'):
        if line:
            folder, n, digest = line.split('\t')
            want[folder] = (int(n), digest)
    bad = 0
    if sorted(want) != sorted(FOLDERS):
        print(f'FAIL the statements: {pin} pins the folders {sorted(want)}, not {sorted(FOLDERS)}')
        bad = 1
    for folder in FOLDERS:
        if folder in want and got[folder] != want[folder]:
            print(f'FAIL the statements of {folder}/: {got[folder][0]} theorems and definitions, not the '
                  f'{want[folder][0]} of {os.path.basename(pin)}, or other statements than it pins')
            bad = 1
    if not bad:
        print('statements: ' + ', '.join(f'{folder}/ {got[folder][0]}' for folder in FOLDERS)
              + f' theorems and definitions, each folder\'s those of {os.path.basename(pin)}')
    return bad


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
