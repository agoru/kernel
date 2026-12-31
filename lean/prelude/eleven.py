"""The eleven lines as one text: `Nine.lean` with its three exchanges replaced by the six, in the order eBTF eFTB eTFB
eBFT eTBF eFBT, each the closed tie at its pivot [p q [q q q]] ~ [q q [q r q]] (front p, cube q, back r), and its `sym`
and `trans` replaced by the meet, `K a c -> K b c -> K a b`. The meet and the three exchanges that `Nine.lean` does
not write, eBTF, eFTB and eBFT, are theorems of `Exchanges.lean` over its nine lines, whose statements prelude/check.sh
reads. The checks compare the lines of the files with this text.

  python3 -I eleven.py NINE OUT        (NINE: prelude/Nine.lean)
"""
import sys


def tie(p, q, r):
    return f'(e{p}{q}{r} : K (tri {p} {q} (tri {q} {q} {q})) (tri {q} {q} (tri {q} {r} {q})))'


def main(nine, out):
    t = open(nine, encoding='utf-8').read()
    three = '  ' + '\n  '.join(tie(*e) for e in ('TFB', 'TBF', 'FBT'))
    three = 'variable ' + three[2:]
    if t.count(three) != 1:
        sys.exit('eleven.py: the exchanges of the nine lines are not eTFB, eTBF, eFBT, written as one variable block')
    six = 'variable ' + '\n  '.join(tie(*e) for e in ('BTF', 'FTB', 'TFB', 'BFT', 'TBF', 'FBT'))
    st = ('variable (sym : ∀ a b : Word, K a b → K b a)\n'
          '  (trans : ∀ a b c : Word, K a b → K b c → K a c)\n  (nest : ')
    if t.count(st) != 1:
        sys.exit('eleven.py: the centre of the nine lines is not sym, trans, nest, written as one variable block')
    meet = 'variable (meet : ∀ a b c : Word, K a c → K b c → K a b)\n  (nest : '
    open(out, 'w', encoding='utf-8').write(t.replace(three, six).replace(st, meet))


if __name__ == '__main__':
    main(*sys.argv[1:])
