"""The whitelist's own reading of what restated/ must hold: every gated declaration that the whitelist marks `eleven` (its
premises lines of the prelude, the two pulls, the meet and exchanges at three letters, one of the pulls or the meet
bound, a tie concluded: a chain over the eleven lines or the nine, a rule over the prelude) is restated in restated/ as a
chain, under its name in the namespace `Tristar3.Restated`; every declaration of restated/ is a chain over the prelude,
but the laws of the whitelist that have a tie among their premises (`LAWS` of same_restated.py), written again there as
rules, and the places of `TiePlaces.lean`, each a rule whose premise is the tie it puts at its place, or a chain where it
has none; and the three letter-free lines the prelude does not write, the two pulls and the meet, are derived from its
lines, each a rule, since its own premise is a tie.

    python3 -I restated.py REPORT        (REPORT: the report the whitelist writes in its work folder)

Prints one line and exits 0 when all holds; else a line `FAIL restated: ...` for each declaration that fails.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from same_restated import LAWS  # noqa: E402

EARLIER = {'pullF_of': 'RULE', 'pullB_of': 'RULE', 'meet_of': 'RULE'}


def main(report):
    rows = [l.rstrip('\n').split('\t') for l in open(report, encoding='utf-8') if not l.startswith('#')]
    verdict = {r[3]: r[4] for r in rows}
    marks_of = {r[3]: r[6].split(',') for r in rows}
    bad, n = 0, 0
    for tree, folder, module, name, v, cats, marks, *rest in rows:
        if 'eleven' not in marks.split(','): continue
        n += 1
        if verdict.get('Tristar3.Restated.' + name[len('Tristar3.'):]) != 'CHAIN':
            print(f'FAIL restated: {name} is a chain over the eleven lines, and no chain of restated/ restates it'); bad = 1
    m, laws = 0, {'Tristar3.Restated.' + n[len('Tristar3.'):] for n in LAWS}
    for tree, folder, module, name, v, *rest in rows:
        if folder != 'restated' or (v == 'RULE' and (name in laws or module == 'TiePlaces')): continue
        m += 1
        if v != 'CHAIN':
            print(f'FAIL restated: {name} of restated/ is read as {v}, not a chain'); bad = 1
    for e, v in EARLIER.items():
        e = 'Tristar3.PreludeLines.' + e
        if verdict.get(e) != v or 'eleven' in marks_of.get(e, []):
            print(f'FAIL restated: the earlier line {e} is not read as a {v.lower()} over the prelude'); bad = 1
    if not bad:
        print(f'restated: {n} rules over the prelude that are chains over the eleven lines or the nine, each restated '
              f'as a chain; {m} chains in restated/, beside the laws of the whitelist and the places; the two pulls and the meet '
              'rules over the prelude')
    return bad


if __name__ == '__main__':
    sys.exit(main(*sys.argv[1:]))
