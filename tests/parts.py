"""The six letter-free lines of the prelude, each failing alone (python3 -I parts.py; standard library only).

The prelude (`lean/prelude/Prelude.lean`) writes six lines that name no letter and the six exchanges
[p q [q q q]] ~ [q q [q r q]]. The six: pushM, u ~ v gives [a u c] ~ [a v c]; pullM, [a u b] ~ [a v b] gives u ~ v;
sym, u ~ v gives v ~ u; nest, [[a b l] d e] ~ [a [b l d] e]; tsen, [a [b l d] e] ~ [a b [l d e]], which is nest with
every word read backwards; trans, u ~ v and v ~ w give u ~ w. For each there is here a set with a ternary act, three
elements for the letters and a relation, in which that line fails and the five others and the six exchanges hold. So none
of the six is a theorem over the eleven other lines. Each statement is a fact of its model.
 M1 pushM: the strings of 0 and 1 of odd length, the act their concatenation, each letter 0; two strings tied when they
    are one but for their last place. The element 1 is the value of no word: at the words every line holds.
 M2 pullM: the elements 0, 1 and 2, the act 0 whatever its words, the letters the three, the tie equality.
 M3 sym: the odd numbers, the act the sum, each letter 1, the tie at most.
 M4 nest: the pairs of bits (h, l), h of the act the sum modulo 2 of h and l of the first word, h of the second and h of
    the third, l of the act that of the second, each letter (0, 0); two pairs tied when their sums h + l agree
    modulo 2.
 M5 tsen: the act of M4 read backwards, its first and third words exchanged.
 M6 trans: the numbers modulo 5, the act the sum, each letter 1, two tied when they differ by -1, 0 or 1.
 M7: in M4 and in M5 the outer associativity [[a b l] d e] ~ [a b [l d e]] fails too: neither nesting gives it with the
    other lines, and the two do (`PreludeLines.glue_of`).
 M8: M2 with its three letters 0 is still a model in which `pullM` alone fails, and in the six models, with one letter, the
    words of one length have one value (read to length nine). So no set of closed ties between words of one length, added
    to the eleven other lines, gives any of the six.
M2, M4, M5 and M6 are finite and read at every element. M1 and M3 are read at every choice of elements of a bounded size;
at every size the lines hold in M1 by the lengths and the places of the strings, and in M3 by arithmetic.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import sys

LINES = ('pushM', 'pullM', 'sym', 'nest', 'tsen', 'trans')
RESULTS = []


def check(name, ok, text):
    RESULTS.append(bool(ok))
    print(f'  {name:4}{"True " if ok else "FAIL "} {text}')


def outer(S, act, tie):
    """whether [[a b l] d e] ~ [a b [l d e]] holds at every choice of words among S"""
    return all(tie(act(act(a, b, l), d, e), act(a, b, act(l, d, e))) for a, b, l, d, e in itertools.product(S, repeat=5))


def lines(E, act, tie, small=None):
    """whether each letter-free line holds at every choice of its words among the elements E, those of the lines of five
    words (nest and tsen) among `small` if it is given"""
    S = E if small is None else small
    pairs = [(u, v) for u in E for v in E]
    near = [(u, v) for u, v in pairs if tie(u, v)]
    ab = [(a, b) for a in S for b in S]
    five = list(itertools.product(S, repeat=5))
    return {
        'pushM': all(tie(act(a, u, c), act(a, v, c)) for u, v in near for a, c in ab),
        'pullM': all(tie(u, v) for u, v in pairs for a, b in ab if tie(act(a, u, b), act(a, v, b))),
        'sym': all(tie(v, u) for u, v in near),
        'nest': all(tie(act(act(a, b, l), d, e), act(a, act(b, l, d), e)) for a, b, l, d, e in five),
        'tsen': all(tie(act(a, act(b, l, d), e), act(a, b, act(l, d, e))) for a, b, l, d, e in five),
        'trans': all(tie(u, w) for u, v in near for w in E if tie(v, w))}


def exchanges(letters, act, tie):
    """the six exchanges at the three letters"""
    return all(tie(act(p, q, act(q, q, q)), act(q, q, act(q, r, q))) for p, q, r in itertools.permutations(letters))


def alone(name, line, letters, E, act, tie, text, small=None):
    got = lines(E, act, tie, small)
    six = exchanges(letters, act, tie)
    out = [n for n in LINES if not got[n]]
    check(name, six and out == [line], f'{text}: the six exchanges hold ({six}), and of the letter-free lines '
          f'{", ".join(n for n in LINES if got[n])} hold and {", ".join(out) or "none"} fails')


def eq(u, v):
    return u == v


def concat(a, b, c):
    return a + b + c


def bits(a, b, c):
    """M4: (h, l) from the pairs a, b, c"""
    return ((a[0] + a[1] + b[0] + c[0]) % 2, b[1])


def stib(a, b, c):
    """M5: the act of M4 read backwards"""
    return bits(c, b, a)


def same(u, v):
    return (sum(u) - sum(v)) % 2 == 0


STR = [''.join(w) for n in (1, 3, 5) for w in itertools.product('01', repeat=n)]
SHORT = [w for w in STR if len(w) <= 3]
PAIRS = list(itertools.product(range(2), repeat=2))
ZERO = ((0, 0),) * 3
alone('M1', 'pushM', ('0', '0', '0'), STR, concat, lambda u, v: len(u) == len(v) and u[:-1] == v[:-1],
      'strings to length 5, one but for the last place', SHORT)
alone('M2', 'pullM', (0, 1, 2), range(3), lambda a, b, c: 0, eq, 'the elements 0, 1 and 2, the act 0 whatever its words')
alone('M3', 'sym', (1, 1, 1), range(1, 16, 2), concat, lambda u, v: u <= v, 'the odd numbers to 15, tied when at most',
      range(1, 8, 2))
alone('M4', 'nest', ZERO, PAIRS, bits, same, 'pairs of bits, tied when their sums agree modulo 2')
alone('M5', 'tsen', ZERO, PAIRS, stib, same, 'the same, the act read backwards')
alone('M6', 'trans', (1, 1, 1), range(5), lambda a, b, c: (a + b + c) % 5, lambda u, v: (u - v) % 5 in (0, 1, 4),
      'the numbers modulo 5, tied at a distance of at most 1')
gone = (outer(PAIRS, bits, same), outer(PAIRS, stib, same))
check('M7', gone == (False, False), 'the outer associativity in M4 and in M5: %s, %s' % gone)


def one_letter(e, act):
    """whether the words of one letter e have one value at each length to nine, whatever their nesting"""
    values = {1: {e}}
    for n in (3, 5, 7, 9):
        values[n] = {act(a, b, c) for i, j in itertools.product(range(1, n, 2), repeat=2) if i + j < n
                     for a, b, c in itertools.product(values[i], values[j], values[n - i - j])}
    return all(len(v) == 1 for v in values.values())


constant = lambda a, b, c: 0
alone('M8', 'pullM', (0, 0, 0), range(3), constant, eq, 'the model of M2 with its three letters 0')
check('M8', one_letter('0', concat) and one_letter(0, constant) and one_letter(1, concat) and one_letter((0, 0), bits)
      and one_letter((0, 0), stib) and one_letter(1, lambda a, b, c: (a + b + c) % 5),
      'with one letter in place of three, two words of one length have one value in each of the six models')

print('ALL', all(RESULTS))
sys.exit(0 if all(RESULTS) else 1)
