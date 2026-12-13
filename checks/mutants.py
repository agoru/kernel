"""The mutants of the checks (python3 checks/mutants.py, from the folder above this one): every check must fail on a
mutant.

Each mutant changes one expected value or one relation in one file: the text OLD, which must occur exactly once in
that file, becomes NEW. The folder's .py files are copied to a fresh temporary folder, the mutant written there, and
the check named run as `python3 -I <check> [args]`. A mutant is caught when the check ends with the line `ALL False`
and a nonzero exit: the check's own comparison fails, not an exception. Every check of run.py, and the library, has at
least one mutant here. The last line is ALL True when every mutant is caught, ALL False otherwise."""
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))

# (file changed, check run with its args, what the mutant changes, OLD, NEW)
MUTANTS = [
    ('flat.py', ['flat.py'], 'relation: z about (-2,1), off the centre tie',
     "Py, Pz = (-2, 0), (-2, 2)", "Py, Pz = (-2, 0), (-2, 1)"),
    ('flat.py', ['flat.py'], 'expected: 126 classes at count 6 for the sixth powers tied to the lap',
     "six == 124)", "six == 126)"),
    ('meet.py', ['meet.py'], 'relation: the meet closed at the lap squared',
     "tm, om, em = group([power(A, n) + power(LAP, -1)])", "tm, om, em = group([power(A, n) + power(LAP, -2)])"),
    ('meet.py', ['meet.py'], 'expected: the binary icosahedral group with 25 elements of order 10',
     "5: {1: 1, 2: 1, 3: 20, 4: 30, 5: 24, 6: 20, 10: 24}}", "5: {1: 1, 2: 1, 3: 20, 4: 30, 5: 24, 6: 20, 10: 25}}"),
    ('meet.py', ['meet.py'], 'expected: 3 involutions modulo the lap squared at n = 3',
     "(3, 24, 24, 2, 24, 1)", "(3, 24, 24, 2, 24, 3)"),
    ('sl23.py', ['sl23.py'], 'relation: the cube of a read as its fourth power',
     "ok(todd_coxeter('ab', [BRAID, 'aaa']) == 24", "ok(todd_coxeter('ab', [BRAID, 'aaaa']) == 24"),
    ('actdual.py', ['actdual.py'], 'expected: 2^(n+1) classes',
     "check(k == 2 ** (n + 1) - 1,", "check(k == 2 ** (n + 1),"),
    ('insert3.py', ['insert3.py', '7'], 'expected: 2^(n+1) + 1 normal forms',
     "if len(vals) != 2 ** (n + 1) - 1:", "if len(vals) != 2 ** (n + 1) + 1:"),
    ('hyper.py', ['hyper.py'], 'relation: the n = 12 closing written (xzy)^2 ~ y^6',
     "CL = [('xyz' * 2, 'y' * 6)]", "CL = [('xzy' * 2, 'y' * 6)]"),
    ('hyper.py', ['hyper.py'], 'expected: 2^13 classes of M at count 12',
     "M12.count() == 2 ** 13 - 1,", "M12.count() == 2 ** 13,"),
    ('hyper.py', ['hyper.py'], 'expected: the class of lap^2 with 23824 writings',
     "M12.size(LAP2) == 23823", "M12.size(LAP2) == 23824"),
    ('hyper.py', ['hyper.py'], 'expected: a chain of 25 moves of M',
     "len(path) - 1 == 26", "len(path) - 1 == 25"),
    ('slopes.py', ['slopes.py'], 'relation: the closing x^a ~ lap^-b',
     "return power(MU, a) + (power(LAP, -b) if b else [])", "return power(MU, a) + (power(LAP, b) if b else [])"),
    ('slopes.py', ['slopes.py'], 'expected: the order of the lap |a - 6b|/(6 - a)',
     "Fraction(2 * d, 6 - a)\n", "Fraction(d, 6 - a)\n"),
    ('trefoil.py', ['trefoil.py'], 'relation: the trefoil relator written xyxYXX',
     "r1 = parse('xyxYXY')", "r1 = parse('xyxYXX')"),
    ('trefoil.py', ['trefoil.py'], 'expected: the abelian invariant Z/|a - 5b|',
     "want = invariant([abs(a - 6 * b)])", "want = invariant([abs(a - 5 * b)])"),
    ('trefoil.py', ['trefoil.py'], 'expected: lambda = -T^6',
     "lam == (-1, 6, 0, -1)", "lam == (-1, -6, 0, -1)"),
    ('tn.py', ['tn.py'], 'expected: two groups of T_4 at five legs',
     "4: {4: 7, 5: 3}", "4: {4: 7, 5: 2}"),
    ('tn.py', ['tn.py'], 'relation: the leg closed as x^n ~ y^n alone',
     "groups = [['yx', 'xz', 'zy'], ['x' * n, 'y' * n, 'z' * n]]", "groups = [['yx', 'xz', 'zy'], ['x' * n, 'y' * n]]"),
    ('classes.py', ['classes.py'], 'expected: 1028 classes at 7 letters for the front alone',
     "[3, 21, 147, 1029]", "[3, 21, 147, 1028]"),
    ('classes.py', ['classes.py'], 'relation: the front of a frame with (c, a) in place of (c, b)',
     "return [[(B, C), (A, A), (C, B)]], [[(A, B), (C, C), (B, A)]]",
     "return [[(B, C), (A, A), (C, A)]], [[(A, B), (C, C), (B, A)]]"),
    ('hyper.py', ['hyper.py'], 'relation: b s a at the leg y written zxy',
     "BSA = {'x': 'zxy', 'y': 'xyz', 'z': 'yzx'}", "BSA = {'x': 'zxy', 'y': 'zxy', 'z': 'yzx'}"),
    ('line.py', ['line.py', '7'], 'expected: 3616 classes with no lift at 7 letters',
     "7: (255, 3615, 2187, 1557)", "7: (255, 3616, 2187, 1557)"),
    ('line.py', ['line.py', '7'], 'relation: the back clause (w, z, z) read as (w, z, x)',
     "BACK = [('x', 'y'), ('z', 'z'), ('y', 'x')]", "BACK = [('x', 'y'), ('z', 'x'), ('y', 'x')]"),
    ('nest.py', ['nest.py'], 'expected: 2^(n+1) classes with the plain centre',
     "k_pl==2**(n+1)-1", "k_pl==2**(n+1)"),
    ('nest.py', ['nest.py'], 'relation: the plain front read [x x w] in place of [x z w]',
     "return [(p,q,w) for (p,q) in sym3(a+b,'yx','xz','zy')]", "return [(p,q,w) for (p,q) in sym3(a+b,'yx','xx','zy')]"),
    ('nest.py', ['nest.py'], 'expected: 3^n + 1 classes for the nesting tie alone',
     "k_nest==3**n and one_string", "k_nest==3**n+1 and one_string"),
    ('nest.py', ['nest.py'], 'relation: the duality read as a turn of the letters',
     "SW={'x':'z','y':'y','z':'x'}", "SW={'x':'z','y':'x','z':'y'}"),
    ('nest.py', ['nest.py'], 'relation: the centre rule written [c f [d e g]]',
     "out.append((c,f,(e,d,g)))", "out.append((c,f,(d,e,g)))"),
    ('nest.py', ['nest.py'], 'relation: the duality on the schema keeping the order of a triplet',
     "a, b, c = t; return (sstar(c), sstar(b), sstar(a))", "a, b, c = t; return (sstar(a), sstar(b), sstar(c))"),
    ('laws.py', ['laws.py'], 'expected: 3388 classes for C + lift at 7 leaves',
     "('C + lift', laws(C, LIFT), {1: 3, 3: 15, 5: 198, 7: 3387})",
     "('C + lift', laws(C, LIFT), {1: 3, 3: 15, 5: 198, 7: 3388})"),
    ('laws.py', ['laws.py'], 'relation: the centre written [z x w] in its third member',
     "C = [('y', 'x', 'w'), ('x', 'z', 'w'), ('z', 'y', 'w')]", "C = [('y', 'x', 'w'), ('x', 'z', 'w'), ('z', 'x', 'w')]"),
    ('laws.py', ['laws.py'], 'relation: the duality keeps the letters',
     "SW = {'x': 'z', 'y': 'y', 'z': 'x'}", "SW = {'x': 'x', 'y': 'y', 'z': 'z'}"),
    ('shell.py', ['shell.py'], 'expected: x^6 ~ lap at every leg with the count of the leg x alone, 250 at count 7',
     "'M6': {3: 15, 5: 63, 7: 243,", "'M6': {3: 15, 5: 63, 7: 250,"),
    ('shell.py', ['shell.py'], 'expected: 49 screws at count 7',
     "'SCREW': {3: 12, 5: 27, 7: 48,", "'SCREW': {3: 12, 5: 27, 7: 49,"),
    ('shell.py', ['shell.py'], 'expected: x^6 ~ lap at the leg x alone with the count of every leg, 243 at count 7',
     "'M6x': {3: 15, 5: 63, 7: 250,", "'M6x': {3: 15, 5: 63, 7: 243,"),
    ('shell.py', ['shell.py'], 'relation: F_6 written yyy ~ xzy',
     "['yyy', 'xyz']", "['yyy', 'xzy']"),
    ('shell.py', ['shell.py'], 'relation: z the screw about (-2, 1), off the centre tie',
     "'z': turn_about((-2, 2))}", "'z': turn_about((-2, 1))}"),
    ('select36.py', ['select36.py'], 'expected: 11 ties whose crossing is one cycle',
     "[len(by[k]) for k in KINDS] == [6, 18, 12], [len(by[k])",
     "[len(by[k]) for k in KINDS] == [6, 18, 11], [len(by[k])"),
    ('select36.py', ['select36.py'], 'relation: the right pairs written (m, pj(m))',
     "[(pj[m], m) for m in L]", "[(m, pj[m]) for m in L]"),
    ('select36.py', ['select36.py'], 'relation: the mirror without reading its pairs backwards',
     "(rel(rev(right), g), rel(rev(left), g))", "(rel(right, g), rel(left, g))"),
    ('select36.py', ['select36.py'], 'relation: the lift dropped, both ways',
     "    if not isinstance(u, str):\n        yield (u[0], u[1], (u[2], c, v))\n"
     "    if not isinstance(v, str):\n        yield ((u, c, v[0]), v[1], v[2])\n", ""),
    ('step.py', ['step.py'], 'expected: the act kept by (x z y) at k = 2 mod 3',
     "WANT_ACT = {0: ['xyz'], 1: [], 2: ['yxz']}", "WANT_ACT = {0: ['xyz'], 1: [], 2: ['xzy']}"),
    ('step.py', ['step.py'], 'expected: the front alone kept by zxy, zyx at k = 2 mod 3',
     "2: ['yxz', 'yzx']}", "2: ['zxy', 'zyx']}"),
    ('step.py', ['step.py'], 'relation: the centre written xy',
     "D = 'yx'", "D = 'xy'"),
    ('toddcoxeter.py', ['slopes.py'], 'the library: a regular action certified at one element more',
     "return len(closure(table)) == n\n", "return len(closure(table)) == n + 1\n"),
]


def run(folder, args):
    r = subprocess.run([sys.executable, '-I'] + [os.path.join(folder, args[0])] + args[1:], cwd=folder,
                       capture_output=True, text=True)
    lines = [ln for ln in (r.stdout + r.stderr).splitlines() if ln.strip()]
    return r.returncode, lines


def main():
    sys.dont_write_bytecode = True
    sys.path.insert(0, HERE)
    import run as runner
    covered = {m[0] for m in MUTANTS}
    missing = [f for f in runner.CHECKS + runner.LIBRARY if f not in covered]
    ok = not missing
    if missing:
        print('FAIL no mutant for %s' % missing)
    for target, args, what, old, new in MUTANTS:
        src = open(os.path.join(HERE, target)).read()
        if src.count(old) != 1:
            print('FAIL %s: the text to change occurs %d times: %r' % (target, src.count(old), old))
            ok = False
            continue
        tmp = tempfile.mkdtemp(prefix='kernel-mutant-')
        try:
            for f in os.listdir(HERE):
                if f.endswith('.py'):
                    shutil.copy(os.path.join(HERE, f), tmp)
            with open(os.path.join(tmp, target), 'w') as fh:
                fh.write(src.replace(old, new))
            rc, lines = run(tmp, args)
        finally:
            shutil.rmtree(tmp)
        caught = rc != 0 and bool(lines) and lines[-1].strip() == 'ALL False'
        fails = [ln for ln in lines if ln.startswith('FAIL')][:2]
        print('%s %s, run %s: %s%s' % ('CAUGHT' if caught else 'MISSED', target, ' '.join(args), what,
                                       ('; ' + ' | '.join(fails)) if fails else ''))
        if not caught:
            print('    exit %d; the last lines: %s' % (rc, lines[-3:]))
        ok &= caught
    print('ALL', ok)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
