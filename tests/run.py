"""The runner of the exact checks (python3 tests/run.py [--fast] [NAME ...], from the folder above this one).

With no name, every check, or with --fast every check but those of SLOW; with names, those checks alone.

Each check runs as `python3 -I <check>` from this folder and passes only when it exits with 0 and its last line is
exactly `ALL True`. Every .py file here is a check, the library `cosets.py`, this runner, or a program that imports
this runner; a file that is none of these fails the run, so that no check is left out silently. The checks run in
parallel. The last line is ALL True or ALL False. Python 3.13 and its standard library alone."""
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))

CHECKS = ['classes.py', 'insert3.py', 'braid.py', 'cube.py', 'models.py', 'sheets.py', 'stabilizer.py',
          'closing.py', 'lengths.py', 'layers.py', 'reflections.py', 'exchange.py', 'twoctx.py', 'collapse.py',
          'initial.py', 'frames3.py', 'finality.py', 'reversal.py', 'layout.py', 'apart.py', 'lengthtwo.py',
          'cycle.py', 'm882.py', 'w343.py', 'bondtwo.py', 'levels.py', 'endballs.py', 'twelvecubes.py', 'psl.py',
          'orders.py', 'commuting.py', 'pgl.py', 'separations.py', 'secondlayer.py', 'parts.py', 'regimes.py',
          'twocolour.py', 'tables.py', 'premises.py', 'families.py', 'mirrors.py', 'counts.py', 'twolengths.py',
          'deeper.py', 'clauses.py']
# The two checks that hold most of the time, left out by --fast: frames3.py, a coset enumeration for each orbit of the
# substitutions; collapse.py, one for each class of the pairs of five letters.
SLOW = ['frames3.py', 'collapse.py']
LIBRARY = ['cosets.py']
TOOLS = ['run.py']


def imports_runner(name):
    with open(os.path.join(HERE, name), encoding='utf-8') as f:
        return any(line.split()[:2] == ['import', 'run'] for line in f)


def run_one(name):
    r = subprocess.run([sys.executable, '-I', os.path.join(HERE, name)], cwd=HERE, capture_output=True, text=True)
    lines = [ln for ln in (r.stdout + r.stderr).splitlines() if ln.strip()]
    ok = r.returncode == 0 and bool(lines) and lines[-1].strip() == 'ALL True'
    return {'ok': ok, 'rc': r.returncode, 'tail': lines[-8:]}


def main(argv):
    fast = '--fast' in argv
    names = [a for a in argv if a != '--fast']
    here = sorted(f for f in os.listdir(HERE) if f.endswith('.py'))
    stray = [f for f in here if f not in CHECKS + LIBRARY + TOOLS and not imports_runner(f)]
    missing = [f for f in CHECKS + LIBRARY + TOOLS if f not in here]
    unknown = [n for n in names if n not in CHECKS]
    if stray or missing or unknown:
        print('FAIL the folder: not classified %s; listed but absent %s; unknown names %s' % (stray, missing, unknown))
        print('ALL False')
        return 1
    todo = names or [c for c in CHECKS if not (fast and c in SLOW)]
    results = {}
    with ThreadPoolExecutor(max_workers=max(1, min(len(todo), os.cpu_count() or 1))) as ex:
        for name, res in zip(todo, ex.map(run_one, todo)):
            results[name] = res
            print('%s %s' % ('PASS' if res['ok'] else 'FAIL', name))
            if not res['ok']:
                print('    exit %s; the last lines:' % res['rc'])
                for ln in res['tail']:
                    print('    ' + ln)
    ok = len(results) == len(todo) and all(r['ok'] for r in results.values())
    print('ALL', ok)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
