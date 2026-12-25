"""The six exchanges of the prelude are closed ties at their pivots, `eXYZ : K [X Y [Y Y Y]] [Y Y [Y Z Y]]`
(prelude/Prelude.lean). A chain that applies an exchange at a word reads it there by `Base6.exch_of`, from the tie and the
five lines that name no letter. `close_exchanges` writes a text stated with the exchanges at every word over the prelude's exchanges:
each binder of an exchange takes its closed type; an exchange applied at its pivot, `(eXYZ Y)`, is the tie itself; and each
application of an exchange to another word, `(eXYZ w ...)`, becomes `((Base6.exch_of carry pullF pullB meet nest eXYZ) w ...)`.
An exchange passed whole, as an argument, is left as it is."""
import re

EXO = '(Base6.exch_of carry pullF pullB meet nest {})'
BINDER = re.compile(r'\((e[TFB]{3}) : ∀ w : Word, K \(tri (\w+) (\w+) \(tri \3 \3 w\)\) \(tri \3 \3 \(tri \3 (\w+) w\)\)\)')
PIVOT = re.compile(r'\((e[TFB]([TFB])[TFB]) \2\)')
HEAD = re.compile(r'(?<=\()(e[TFB]{3}) (?![:])')


def close_exchanges(text):
    """the text over the prelude's exchanges; a module that reads an exchange at a word and imports nothing of the prelude
    imports Base6"""
    text = BINDER.sub(lambda m: f'({m.group(1)} : K (tri {m.group(2)} {m.group(3)} (tri {m.group(3)} {m.group(3)} '
                      f'{m.group(3)})) (tri {m.group(3)} {m.group(3)} (tri {m.group(3)} {m.group(4)} {m.group(3)})))',
                      text)
    text = PIVOT.sub(r'\1', text)
    text = HEAD.sub(lambda m: EXO.format(m.group(1)) + ' ', text)
    if 'Base6.exch_of' in text and not re.search(r'^public import Base6$', text, re.M):
        assert text.startswith('module\n\nprelude\n'), text[:40]
        text = 'module\n\nprelude\npublic import Base6\n' + text[len('module\n\nprelude\n'):]
    return text
