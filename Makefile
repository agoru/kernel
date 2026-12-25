# The article, the Lean and the exact computations, run from this folder.
#   make            the article, latex/kernel.pdf
#   make lean       every Lean file built, and no theorem found to depend on an axiom (lean/check.sh); its work folder
#                   is WORK, as in `make lean WORK=/tmp/check`
#   make build      the Lake project (lake build)
#   make palomar    the Palomar entry checked in Lean's kernel (lake comparator), which needs bubblewrap
#   make tests      every exact computation in Python (tests/run.py)
#   make closure    the program of the closure through seventeen letters, from tests/closure.c; run by hand
#   make all        the article, the Lean and the exact computations
#   make clean      removes the article's build files, but not the PDF; make distclean removes everything built here
# The article needs a TeX distribution with latexmk, BibTeX and TikZ; the Lean needs Lean 4.35.0 and no library; the
# computations need Python 3.13 and its standard library alone, and the closure a C compiler.

PYTHON ?= python3
CC ?= cc
WORK ?=

.PHONY: article lean build palomar tests all clean distclean

article:
	cd latex && latexmk -pdf -interaction=nonstopmode -halt-on-error kernel.tex

lean:
	bash lean/check.sh $(WORK)

build:
	cd lean && lake build

palomar:
	cd lean && lake comparator --config palomar/comparator.json

tests:
	$(PYTHON) tests/run.py

closure: tests/closure.c
	$(CC) -O2 -o $@ $<

all: article lean tests

clean:
	cd latex && latexmk -c kernel.tex

distclean:
	cd latex && latexmk -C kernel.tex && rm -f kernel.bbl
	rm -rf closure lean/.lake
