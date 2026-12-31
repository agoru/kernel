#!/usr/bin/env bash
# The Lean of the kernel, built and checked. Lean 4.35.0: ~/.lean/lean-4.35.0-linux/bin if present, else `lean` on PATH.
#   lean/check.sh [WORK]
# Every file is a module of Lean's module system (its first line is `module`).
# - `ternary/`, the kernel: `Prelude3` (a variable sort of words, a variable act and the law) and the fourteen modules of
#   KMODS below. Its check: the .lean files of `ternary/` are those fifteen and no other, and the roots of the library
#   Ternary in lakefile.toml are those files; every file is `module`, then `prelude`, imports files of `ternary/` alone,
#   and outside its comments has none of `axiom`, `opaque`, `unsafe`, `extern`, `implemented_by`, `partial`,
#   `inductive`, `structure`, `class`, `instance`, `def`, `abbrev`, `Eq`, `And`, `Or`, `Exists`, `False`, `True`,
#   `Nat`, `Classical`, a recursor, `noConfusion`, `match`, `by`, `sorry`, `decide`, `private`, `protected`, a declared name with a component that begins with `_`, a name quoted in `«»`, a constant of the word (`Word.`),
#   the symbols of a connective or of an equation, or `Type` but in the line that declares the two variables; then Lean
#   builds each file with `ternary/` alone on its path and every `#print axioms` line says "does not depend on any
#   axioms". Every theorem of the kernel says: for every relation `R` on words that holds the rules it names, `R u v`;
#   the relation is a bare variable, and no relation is defined. No type is declared at all: the words are the variable
#   `Word`. Its statements are pinned with those of the folders below (`restated/`'s check, `statements.tsv`).
# - `prelude/`: the prelude of twelve lines over a variable sort of words, the nine and the eleven lines (carry, pullF,
#   pullB, the six exchanges, the meet, nest) equivalent to it, with the theorems that derive each from the other, what
#   they give, and the kernel's theorems read over the eleven.
#   Its check is its own, `prelude/check.sh`, run here with the command of the audits built below: the kernel's
#   modules written again over a variable sort and built apart, the files those of its list, every file `module` and
#   `prelude` with no axiom, inductive type, recursor, `Eq`, connective or tactic in its text, the lines of the prelude
#   word for word in each file read over them, and no constant depending on an axiom. Reused as native/ is. Its counts
#   are printed on a line of their own.
# - `native/`: congruences and derived rules proved from the kernel's rules, beside the kernel (steps in place of an
#   induction, laws carried to a frame, readings with Horn rules), over a variable sort of words and a variable act.
#   Its check is its own, `native/check.sh`, run here after prelude/'s on the kernel's modules that prelude/check.sh
#   writes over the same variables: the files are those of its lists, each is `module` and `prelude` with no
#   definition (but the readings), inductive type, recursor, constant of the kernel's word, `Eq`, `False` or tactic in
#   its text, imports files of `native/` and those modules alone, and no constant depends on an axiom.
#   A run that reuses an earlier run's outputs (KERNEL_LEAN_REUSE) takes that run's verdict when the files the check
#   reads are the same. On a run that reuses none, it runs beside the checks of lemmas/ and results/, which read
#   nothing it writes, and its line is printed in its place, before theirs. Its counts are printed on a line of their own.
# - `lemmas/`: the general lemmas over the prelude's rules that name no letter, and their corollaries. Its check is its
#   own, `lemmas/check.sh`, run after prelude/'s on its built modules: the files those of its list, the form of every
#   file, the statement of each corollary that of the kernel's theorem it reads, and no constant
#   depending on an axiom. Reused as native/ is. Its counts are printed on a line of their own.
# - `results/`: the derivations of the article's other results, each over the lines it names. Its check is its own,
#   `results/check.sh`, run after lemmas/'s on its built modules: the files those of its list, the form of every file,
#   and no constant depending on an axiom. Reused as native/ is. Its counts are printed on a line of their own.
# - `restated/`: the chains over the eleven lines, or the nine, that bind a letter-free line the prelude does not write
#   (pullF, pullB, the meet), each stated over the prelude and proved from it (restated/README.md). Its check is its
#   own, `restated/check.sh`, run after those of native/ and results/, whose modules,
#   with those of prelude/ and lemmas/, it scans: the form of every file, Lean's build, the theorems those of the pin
#   `restated/statements.sha256`, each chain over the eleven lines in the other folders stated there, and no constant
#   depending on an axiom. Reused as results/ is. Its counts are printed on a line of their own. After the whitelist,
#   `restated/restated.py` reads its report: every declaration it marks `eleven` is restated in restated/ as a chain, every
#   theorem of restated/ is a chain, and those three are theorems over the prelude.
# - `whitelist/`: the whitelist, run last, on every module built above (its README; `whitelist/Whitelist.lean`): a
#   declaration may mention only the sort of words, the act, the letters, the tie, formulas as hypotheses (for
#   a chain, the lines alone), `∀` over words, `→`, and earlier declarations of the same kind, at every depth of its type
#   and its proof; every module built is gated, none semantic, but the scan's command, which imports Lean. Every failure
#   must be a line of `whitelist/ledger.tsv`, which is empty, every line met by one; and, whatever the ledger says, the
#   three claims of the article's appendix on the formalization hold of every module read: every constant a named word
#   or formula, or a declaration (a theorem, or a definition whose value is a proof) that ends in a tie, none that is or
#   names an inductive type, a constructor or a recursor, and none that imports a module of Lean's library. The whitelist's own cases are read first. Reused as results/ is.
# - the statements, last: the theorems and definitions of `ternary/` (read in the copies over a variable sort that
#   prelude/check.sh builds), `prelude/`, `native/`, `lemmas/` and `results/` are those of `statements.tsv`, folder by
#   folder, each under its name in its module, with its binders and its statement (`statements.py`, on the scans that
#   restated/check.sh writes): a theorem dropped, added, renamed, moved or stated otherwise fails, and a proof may change
#   if Lean and the whitelist pass it. The theorems of `restated/` have their own pin, `restated/statements.sha256`.
# - the Palomar entries (`palomar/entries.py`): the Challenge, the Solution and `comparator.json` of each of the three name
#   the same theorems, and each is the statement of the library's theorem that proves it, binder for binder, on the same
#   scans. The entries are read as text and not built.
# Then the audit, which reads Lean's environment rather than the text: `axioms/Audit.lean` finds no axiom in any
# constant of `ternary/` and no theorem there that names a recursor. The modules built and audited must each be the
# files of `ternary/`.
set -uo pipefail
D=$(cd "$(dirname "$0")" && pwd)
W=$(mkdir -p "${1:-/tmp/kernel-lean-check}" && cd "${1:-/tmp/kernel-lean-check}" && pwd)
export PATH="$HOME/.lean/lean-4.35.0-linux/bin:$PATH"
# Every check is a fresh one: Lean reads every file. Optional, reusing an earlier run, off unless one of these is set:
# - KERNEL_LEAN_STORE, a folder that keeps the runs of Lean (leanmemo.py). A run whose key is there (the version of Lean,
#   its source, and the key of every module it reads, at every depth) takes its messages, its exit code and its files from
#   there; the whitelist keeps its rows there module by module.
# - KERNEL_LEAN_REUSE, the work folder of an earlier run made with keys (KERNEL_LEAN_KEYS=1). Each run of Lean writes the
#   key of its inputs beside its output, and a step whose key is that of the same step of the earlier run takes its output.
#   A step has a second key, by the modules it imports alone (`lean --deps`), where each name finds one file only.
# Lean writes the same bytes for the same inputs, so an output taken from there is the one Lean would write.
export KERNEL_LEAN_STORE=${KERNEL_LEAN_STORE-} KERNEL_LEAN_WORK="$W"
bad=0; total=0; kernel=0; built=""; rm -f "$W/scan.tsv"
# the files of ternary/, in the order of their imports
KMODS="Prelude3 Q6 Q6Rows Q6Hub Q6Braid Q6Tower Q6Merge Q6Scale Q6Turns Q6Levels5 Q6Meet9 Q6Frame5 Q6Colour Q6Cubes Q6Quot"
# Every run of Lean goes through leanrun; the keys of the steps, when they are asked for.
R=${KERNEL_LEAN_REUSE:-}; K=${KERNEL_LEAN_KEYS:-}; [ -n "$R" ] && K=1; LEANID=""; PFX=""
[ -n "$K" ] && LEANID="$(lean --version 2>&1) $(lean --print-prefix 2>&1)" && PFX=$(lean --print-prefix 2> /dev/null)
roots() {  # folder -> the first components of the module names Lean finds there: each folder (a link to one too, as
  # Lean follows it) and each .olean (its name without .olean) directly in it, one a line, sorted, each once
  (cd "$1" && find . -mindepth 1 -maxdepth 1 \( -xtype d -o -name '*.olean' \) -printf '%f\n') | sed 's/\.olean$//' \
    | LC_ALL=C sort -u
}
# those of Lean's own library (no second key without them)
LIBO=""; if [ -n "$PFX" ]; then LIBO=$(roots "$PFX/lib/lean") || PFX=""; fi
[ -n "$LIBO" ] || PFX=""
key() {  # folder the names are relative to, source, colon-separated folders, output asked for -> the key of a step
  # The sha256 of: the version of Lean, the name of the source and the output asked for, each ended by a NUL; the sha256
  # of the source; and for each folder its name relative to the first argument, then for every file under it that is
  # not a directory and not one this script writes (.out, .scan, .key, .rc), sorted by path, its sha256 and its path
  # ended by a NUL (sha256sum -z, which does not escape names). A file that cannot be read fails the key, and a step
  # with no key is not reused.
  local base=$1 src=$2 dirs=$3 want=$4 d
  {
    printf '%s\0%s\0%s\0' "$LEANID" "${src##*/}" "$want"
    sha256sum < "$src" || exit 1
    local IFS=:
    for d in $dirs; do
      printf 'folder\0%s\0' "${d#"$base"/}"
      if [ -d "$d" ]; then
        (cd "$d" && find . ! -type d ! -name '*.out' ! -name '*.scan' ! -name '*.key' ! -name '*.rc' -print0 \
          | LC_ALL=C sort -z | xargs -0 -r sha256sum -z --) || exit 1
      fi
    done
  } | sha256sum | cut -c1-64
}
ikey() {  # folder of the source, source stem, LEAN_PATH, output asked for -> the key of a step by the modules it imports
  # The sha256 of: the version of Lean, the LEAN_PATH with the work folder taken out of it, the name of the source and the
  # output asked for, each ended by a NUL; the sha256 of the source; then for each line `lean --deps` prints, in its
  # order, outside Lean's own library: the path relative to the work folder and the second key of the step that wrote
  # it, each ended by a NUL, and for every file of that module (its path without .olean and any extension), sorted, not
  # one this script writes, its sha256 and its path ended by a NUL. No key when Lean cannot read the imports, a module
  # is not in ternary/ of the work folder, its step has no second key, or a file cannot be
  # read; and none while the first component of a module's name is found in two of ternary/
  # and axioms/ of the work folder, or in one of them and in Lean's library.
  local src=$1 n=$2 lp=$3 want=$4 deps p s k dup
  [ -n "$PFX" ] || return 1
  dup=$({ printf '%s\n' "$LIBO"; for d in ternary axioms; do
           if [ -d "$W/$d" ]; then roots "$W/$d" || exit 1; fi; done; } | LC_ALL=C sort | uniq -d) || return 1
  [ -z "$dup" ] || return 1
  deps=$(cd "$src" && LEAN_PATH="$lp" lean --deps "$n.lean" 2> /dev/null) || return 1
  {
    printf 'imports\0%s\0%s\0%s\0%s\0' "$LEANID" "${lp//"$W/"/}" "$n.lean" "$want"
    sha256sum < "$src/$n.lean" || exit 1
    while IFS= read -r p; do
      [ -n "$p" ] || continue
      case $p in "$PFX"/*) continue ;; esac
      case $p in "$W"/ternary/*.olean) ;;
        *) exit 1 ;;
      esac
      s=${p%.olean}
      [ -f "$s.out.key" ] && k=$(sed -n 2p "$s.out.key") && [ -n "$k" ] || exit 1
      printf 'import\0%s\0%s\0' "${p#"$W"/}" "$k"
      for f in "$s".*; do case $f in *.out|*.scan|*.key|*.rc) ;; *) printf '%s\0' "${f#"$W"/}" ;; esac; done \
        | LC_ALL=C sort -z | (cd "$W" && xargs -0 -r sha256sum -z --) || exit 1
    done <<< "$deps"
  } | sha256sum | cut -c1-64
}
held() {  # output file relative to the work folder, key, line of the key file: the earlier run holds that output, its
  # exit code and that key on that line
  [ -n "$R" ] && [ -n "$2" ] && [ -f "$R/$1" ] && [ -f "$R/$1.rc" ] && [ -f "$R/$1.key" ] \
    && [ "$(sed -n "${3:-1}p" "$R/$1.key")" = "$2" ]
}
leanrun() {  # output file, folder of the source, source stem, LEAN_PATH, [the .olean to write] -> Lean's exit code
  local out=$1 src=$2 n=$3 lp=$4 o=${5:-} k="" ik="" rel rc f
  rel=${out#"$W"/}
  rm -f "$out.key" "$out.rc"   # a key or an exit code left by an earlier run in this folder is not this run's
  if [ -n "$o" ]; then         # nor are the files Lean wrote for this step in an earlier run, nor its record
    for f in "${o%.olean}".*; do case $f in *.build.key) rm -f "$f" ;; *.out|*.scan|*.key|*.rc) ;; *) rm -f "$f" ;; esac; done
  fi
  if [ -n "$K" ]; then k=$(key "$W" "$src/$n.lean" "$lp" "${o#"$W"/}") || k=""; fi
  if held "$rel" "$k"; then
    ik=$(sed -n 2p "$R/$rel.key")    # the same inputs, so the same second key
  elif [ -n "$K" ]; then
    ik=$(ikey "$src" "$n" "$lp" "${o#"$W"/}") || ik=""
  fi
  if held "$rel" "$k" || held "$rel" "$ik" 2; then
    cp "$R/$rel" "$out"; rc=$(cat "$R/$rel.rc")
    if [ -n "$o" ]; then
      f=${o#"$W"/}
      for f in "$R/${f%.olean}".*; do
        case $f in *.build.key) cp "$f" "${o%/*}/" ;; *.out|*.scan|*.key|*.rc) ;; *) [ -f "$f" ] && cp "$f" "${o%/*}/" ;; esac
      done
    fi
  else
    LEAN_PATH="$lp" python3 -I -B "$D/leanmemo.py" "$out" "$src" "$n" ${o:+"$o"}; rc=$?
  fi
  if [ -n "$k" ]; then printf '%s\n%s\n' "$k" "$ik" > "$out.key"; echo "$rc" > "$out.rc"; fi
  return "$rc"
}
# The files of ternary/ and their form: KMODS and no other file, and in every file the form the header names. And
# lakefile.toml: the roots of each library are the files of its folder (in native/, all but those that print axioms).
if python3 -I - "$D" "$KMODS" > "$W/ternary.out" 2>&1 <<'TERNARY'
import os, re, sys, tomllib
d, kmods = sys.argv[1], sys.argv[2].split()
def code(t):   # the text outside comments, read left to right as Lean reads it
    out, depth, i = [], 0, 0
    outside, inside = re.compile(r'--|/-|-/'), re.compile(r'/-|-/')
    while True:
        m = (outside if depth == 0 else inside).search(t, i)
        if m is None: break
        if depth == 0: out.append(t[i:m.start()])
        if m.group() == '--':
            j = t.find('\n', m.end()); i = len(t) if j < 0 else j; continue
        if m.group() == '/-': depth += 1
        elif depth > 0: depth -= 1
        else: out.append(m.group())
        i = m.end()
    if depth == 0: out.append(t[i:])
    return ''.join(out)
LAW = 'variable {x y z : Word} {R : Word → Word → Prop}'
def horn(s, rule):
    """Read s as a Horn clause of R: word variables, premises that are ties, a tie; a word is a letter, a word
    variable, or `tri` of three words. A rule writes `∀ binders,` and its premises with `→`; a theorem writes its
    binders before the colon. Returns what is not so, or None."""
    toks = re.findall(r'[(){}:,]|→|∀|[^\s(){}:,→∀]+', s)
    i, words = [0], {'x', 'y', 'z'}
    def take(want=None):
        if i[0] >= len(toks): raise ValueError('the statement ends early')
        tk = toks[i[0]]
        if want is not None and tk != want: raise ValueError(f'{tk} where {want} is written')
        i[0] += 1; return tk
    def word():
        tk = take()
        if tk == '(':
            take('tri'); word(); word(); word(); take(')'); return
        if tk not in words: raise ValueError(f'{tk} is not a word')
    def tie():
        take('R'); word(); word()
    def binders(close_with):
        while i[0] < len(toks) and toks[i[0]] in '({':
            op = take(); cl = ')' if op == '(' else '}'
            names = []
            while toks[i[0]] != ':': names.append(take())
            take(':')
            if toks[i[0]] == 'Word':
                take('Word'); words.update(names)
            elif not rule:
                if len(names) != 1: raise ValueError('two premises in one binder')
                tie()
            else: raise ValueError(f'({" ".join(names)} : {toks[i[0]]} is not a variable of a word')
            take(cl)
    try:
        if rule:
            take('∀'); binders(','); take(',')
            while True:
                tie()
                if i[0] == len(toks): break
                take('→')
        else:
            binders(':'); take(':'); tie()
            if i[0] != len(toks): raise ValueError(f'{toks[i[0]]} after the tie')
    except (ValueError, IndexError) as ex: return str(ex)
    return None
rules, blocks, n = {}, {}, 0
bad = 0
files = sorted(f[:-5] for f in os.listdir(os.path.join(d, 'ternary')) if f.endswith('.lean'))
if files != sorted(kmods): print(f'FAIL ternary: the .lean files of ternary/ are {files}, not {sorted(kmods)}'); bad = 1
with open(os.path.join(d, 'lakefile.toml'), 'rb') as fh:
    libs = {lib['name']: (lib['srcDir'], lib['roots']) for lib in tomllib.load(fh)['lean_lib']}
for lib, top in (('Ternary', 'ternary'), ('Lines', 'prelude'), ('Native', 'native'), ('Lemmas', 'lemmas'),
                 ('Results', 'results'), ('Restated', 'restated')):
    want = sorted(f[:-5] for f in os.listdir(os.path.join(d, top)) if f.endswith('.lean')
                  and not (top == 'native' and f.startswith('Axioms')))
    if libs.get(lib, ('', []))[0] != top or sorted(libs[lib][1]) != want:
        print(f'FAIL {top} lakefile.toml: the roots of {lib} are not the files of {top}/'); bad = 1
SIG = 'variable {Word : Type} {tri : Word → Word → Word → Word}'
BAN = [r'\baxiom\b', r'\bopaque\b', r'\bunsafe\b', r'\bextern\b', r'\bimplemented_by\b', r'\bpartial\b',
       r'\binductive\b', r'\bstructure\b', r'\bclass\b', r'\binstance\b', r'\bdef\b', r'\babbrev\b', r'\bEq\b',
       r'\bAnd\b', r'\bOr\b', r'\bExists\b', r'\bFalse\b', r'\bTrue\b', r'\bNat\b', r'\bClassical\b', r'\.rec\b',
       r'\.recOn\b', r'\.casesOn\b', r'\.brecOn\b', r'noConfusion', r'\bmatch\b', r'\bby\b', r'\bsorry\b',
       r'\bdecide\b', r'native_decide', r'\bWord\.', r'\bType\b', r'∃', r'∧', r'∨', r'¬', r'=(?!>)(?<!:=)',
       r'\bprivate\b', r'\bprotected\b', r'\b(?:theorem|def|abbrev|namespace)\s+(?:[^\s.]+\.)*_', r'«']
for f in files:
    t = open(os.path.join(d, 'ternary', f + '.lean'), encoding='utf-8').read()
    if not t.startswith('module\n\nprelude\n'): print(f'FAIL form ternary/{f}: not module, then prelude'); bad = 1
    c = code(t)
    if c.count(SIG) != 1: print(f'FAIL form ternary/{f}: the two variables are not declared once, as {SIG}'); bad = 1
    c = c.replace(SIG, '')
    for b in BAN:
        if re.search(b, c): print(f'FAIL form ternary/{f}: has {b}'); bad = 1
    for imp in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(.*)$', c, re.M):
        for m in imp.split():
            if m not in files: print(f'FAIL form ternary/{f}: imports {m}, no file of ternary/'); bad = 1
    # The law: the block of Prelude3, byte for byte, its rules each a Horn clause of R.
    law = re.search(r'^' + re.escape(LAW) + r'\n((?:  \(.*\)\n)+)', c, re.M)
    if c.count(LAW) != 1 or law is None: print(f'FAIL form ternary/{f}: the law is not declared once, as {LAW}'); bad = 1
    elif f == 'Prelude3':
        for r in law.group(1).splitlines():
            m = re.fullmatch(r'  \((tie_\w+) : (.*)\)', r)
            if m is None: print(f'FAIL form ternary/{f}: {r.strip()} is no rule'); bad = 1; continue
            rules[m.group(1)] = law.group(1)
            e = horn(m.group(2), True)
            if e: print(f'FAIL form ternary/{f}: the rule {m.group(1)} is not a Horn clause of R: {e}'); bad = 1
    if law is not None: blocks[f] = law.group(1)
    # Each theorem: word variables and premises that are ties, and a tie.
    for m in re.finditer(r'^theorem (\S+)((?:(?!:=).)*?) :=', c, re.S | re.M):
        n += 1; e = horn(m.group(2), False)
        if e: print(f'FAIL form ternary/{f}: the statement of {m.group(1)} is not a Horn clause of R: {e}'); bad = 1
for f, blk in sorted(blocks.items()):
    if 'Prelude3' in blocks and blk != blocks['Prelude3']:
        print(f'FAIL form ternary/{f}: its law is not the law of Prelude3, byte for byte'); bad = 1
if not bad: print(f'ternary  {len(files)} files, and the roots of each library in lakefile.toml those of its folder; each module and prelude, no axiom, definition, '
                  'type, recursor, constant of the word, connective, equation or tactic; the law of Prelude3 in each, '
                  f'its {len(rules)} rules and the {n} theorems each a Horn clause of R')
sys.exit(bad)
TERNARY
then cat "$W/ternary.out"; else bad=1; cat "$W/ternary.out"; fi
run() {  # folder, file stem: the kernel, whose files and form are checked above; here Lean and the axioms
  local dir=$1 n=$2 out rc a o p t
  mkdir -p "$W/$dir"; out="$W/$dir/$n.out"
  leanrun "$out" "$D/$dir" "$n" "$W/$dir" "$W/$dir/$n.olean"; rc=$?
  a=$(grep -c "does not depend on any axioms" "$out"); o=$(grep -vc "does not depend on any axioms" "$out")
  p=$(grep -cE "^[[:space:]]*#print axioms" "$D/$dir/$n.lean")
  t=$p; kernel=$((kernel + t)); total=$((total + t)); built="$built $n"
  printf '%s\t%s\t%s\n' "$dir" "$n" "$t" >> "$W/scan.tsv"
  printf '%-8s %-12s exit %s, %3s theorems, %3s with no axiom, %s other lines\n' "$dir" "$n" "$rc" "$t" "$a" "$o"
  if [ "$rc" -ne 0 ] || [ "$o" -ne 0 ] || [ "$a" -ne "$p" ]; then bad=1; echo "FAIL $dir/$n"; tail -5 "$out"; fi
}
for n in $KMODS; do run ternary "$n"; done
mkdir -p "$W/axioms"; LP="$W/axioms:$W/ternary"
# AuditCmd, the command of the audits, imports Lean alone: it is built with no folder of the kernel on its LEAN_PATH,
# so a change to the kernel leaves its inputs unchanged
if leanrun "$W/auditcmd.out" "$D/axioms" AuditCmd "$W/axioms" "$W/axioms/AuditCmd.olean" \
  && leanrun "$W/audit.out" "$D/axioms" Audit "$LP"; then
  echo "audit    every constant of ternary/: no axiom, no recursor named by a theorem"
else bad=1; echo "FAIL audit"; cat "$W/auditcmd.out"
  grep -hE "AXIOM|RECURSOR|error" "$W/audit.out" 2> /dev/null | head -20; fi
if python3 -I - "$D" "$W" "$built" <<'PY'
import glob, os, re, sys
d, w, built = sys.argv[1], sys.argv[2], set(sys.argv[3].split())
def stems(*folders):
    return {os.path.basename(p)[:-len('.lean')] for f in folders for p in glob.glob(os.path.join(d, f, '*.lean'))}
files = stems('ternary')
def read(outs, tail):  # the modules that Lean's audit reported, from its output, not from the text of the audit files
    got = set()
    for o in outs:
        if not os.path.exists(os.path.join(w, o)): continue
        for m in re.findall(r'audit \[([^\]]*)\]: \d+ constants, ' + tail, open(os.path.join(w, o)).read(), re.M):
            got |= set(m.replace(',', ' ').split())
    return got
audited = read(('audit.out',), r'no axiom, no recursor named by a theorem')
ok = True
for name, got, want, where in (('built', built, files, 'ternary/'), ('audited', audited, files, 'ternary/')):
    if got != want:
        ok = False
        print(f'FAIL the modules {name} are not the files of {where}: '
              f'missing {sorted(want - got)}, not a file {sorted(got - want)}')
sys.exit(0 if ok else 1)
PY
then echo "modules  every file of ternary/ built and audited"
else bad=1; fi
# prelude/: its own check, with the command of the audits built above. With keys, the key of its inputs is written
# beside its verdict: the version of Lean and that of Python, which runs its checks and gen_kernel.py, and the name and
# the bytes of each file the check reads (every file of prelude/ but its README.md: the check, gen_kernel.py, eleven.py,
# the Lean; the Lean of ternary/, which gen_kernel.py writes again over a variable sort; and the four files of axioms/ it
# builds or imports). It is reused
# as native/ is.
pk=""
[ -n "$K" ] && pk=$( { printf '%s\0' "$LEANID" "$(python3 -I -c 'import sys; print(sys.version)' 2>&1)"; cd "$D" && find prelude ternary axioms/AuditCmd.lean axioms/ScanCmd.lean \
  axioms/ScanPrelude.lean axioms/AuditPrelude.lean -type f ! -path prelude/README.md ! -path '*/__pycache__/*' -print0 \
  | LC_ALL=C sort -z | xargs -0 -r sha256sum --; } 2> /dev/null | sha256sum | cut -c1-64)
rm -f "$W/prelude.key" "$W/prelude.verdict" "$W/prelude.built"
# The builds of prelude/ and lemmas/ in the work folder, for the steps that import them: the one this run's own step
# made; or, when that step took an earlier run's verdict, the earlier run's build of the same key, copied with it; or
# else one made now by its check (which first removes its folder), so a build already in the work folder, possibly
# older than the inputs, is never read. With keys, a complete build has its key beside it (NAME.built, written once
# the check that made it passed, or the copy ended), and a run that reuses this one copies that build only when its own
# key is the same: the check reads no other file, so it would write the same bytes, as a reused run of Lean does.
pbuilt=0; lbuilt=0
take_build() {  # name (prelude or lemmas), key: the earlier run's build of that name with that key, copied here
  [ -n "$R" ] && [ -n "$2" ] && [ -d "$R/$1" ] && [ "$(cat "$R/$1.built" 2> /dev/null)" = "$2" ] \
    && rm -rf "$W/$1" && cp -R "$R/$1" "$W/$1" && echo "$2" > "$W/$1.built"
}
prelude_build() { [ "$pbuilt" = 1 ] || { bash "$D/prelude/check.sh" "$W" > "$W/prelude.build.out" 2>&1 && pbuilt=1 \
  && { [ -z "$pk" ] || echo "$pk" > "$W/prelude.built"; }; }; }
lemmas_build() { [ "$lbuilt" = 1 ] || { bash "$D/lemmas/check.sh" "$W" > "$W/lemmas.build.out" 2>&1 && lbuilt=1 \
  && { [ -z "$lk" ] || echo "$lk" > "$W/lemmas.built"; }; }; }
if [ -n "$R" ] && [ "$bad" -ne 0 ]; then echo "prelude  not checked: a step above failed on a run that reuses an earlier run's outputs"
elif [ -n "$R" ] && [ -n "$pk" ] && [ -f "$R/prelude.verdict" ] && [ "$(cat "$R/prelude.key" 2> /dev/null)" = "$pk" ]; then
  cp "$R/prelude.key" "$R/prelude.verdict" "$W/"; cat "$W/prelude.verdict"; take_build prelude "$pk" && pbuilt=1
elif bash "$D/prelude/check.sh" "$W" > "$W/prelude.out" 2>&1 && tail -1 "$W/prelude.out" | grep -qx 'PRELUDE: ALL GOOD'; then
  pbuilt=1; echo "prelude  $(grep -E '^counts: ' "$W/prelude.out" | sed 's/^counts: //') (prelude/check.sh)" > "$W/prelude.verdict"
  [ -n "$pk" ] && echo "$pk" > "$W/prelude.key" && echo "$pk" > "$W/prelude.built"; cat "$W/prelude.verdict"
else bad=1; echo "FAIL prelude"; grep -E '^FAIL' "$W/prelude.out" | head -8; fi
# native/: its own check, on the kernel's modules over a variable sort that prelude/check.sh builds (built here when
# prelude/'s verdict was reused). With keys, the key of its inputs is written beside its verdict: the version of Lean,
# and the name and the bytes of each file the check reads (every file of native/ but its README.md: the check and the
# Lean; the Lean of ternary/, which prelude/gen_kernel.py writes again over a variable sort; every file of prelude/ but
# its README.md, whose check writes and builds those modules for Lean to import; and the command of the audits,
# axioms/AuditCmd.lean).
# A run that reuses an earlier run takes that run's verdict when it passed with the same key: the check reads no other
# file, so it would print the same line. On such a run it is not run once a step above has failed.
# A run that reuses none runs the check in the background, once the prelude's check has passed (so its build is in the
# work folder), beside the checks of lemmas/ and results/: native/check.sh writes WORK/native and native.out alone,
# which those two neither read nor write, and no step writes what it reads (the sources and the prelude's build in
# WORK/prelude) while it runs. What the steps of lemmas/ and results/ print (stdout and stderr) waits in
# after-native.out until the check ends; then the line of native/ is printed, and after it those lines, in the order a
# run one step after another prints them to a caller that reads stdout and stderr as one stream (2>&1). The check runs
# in a process group of its own (bash's `set -m`, on for that one command), its input /dev/null, as a command run in
# the background has without `set -m`; while it runs, an exit of this script, an interrupt or a termination included
# (not a kill by SIGKILL, which no trap sees), ends that group, so no part of it outlives the run and writes into
# WORK/native after it.
nk=""
[ -n "$K" ] && nk=$( { printf '%s\0' "$LEANID"; cd "$D" && find native ternary prelude \
  axioms/AuditCmd.lean -type f \
  ! -path native/README.md ! -path prelude/README.md ! -path '*/__pycache__/*' -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum --; } 2> /dev/null | sha256sum | cut -c1-64)
rm -f "$W/native.key" "$W/native.verdict" "$W/after-native.out"
native_line() {  # 0 when native/check.sh passed, else 1: its line, and its verdict (with its key) when it passed
  if [ "$1" = 0 ]; then
    echo "native   $(grep -E '^axioms: ' "$W/native.out" | sed 's/^axioms: //'); read over the lines: $(grep -E \
      '^readings over the lines: ' "$W/native.out" | sed 's/^readings over the lines: //'), and its exact checks (native/check.sh)" \
      > "$W/native.verdict"
    [ -n "$nk" ] && echo "$nk" > "$W/native.key"; cat "$W/native.verdict"
  else bad=1; echo "FAIL native"; grep -E '^FAIL' "$W/native.out" | head -12; tail -3 "$W/native.out"; fi
}
nbg=""
trap '[ -z "$nbg" ] || kill -TERM -- -"$nbg" 2> /dev/null' EXIT
if [ -n "$R" ] && [ "$bad" -ne 0 ]; then echo "native   not checked: a step above failed on a run that reuses an earlier run's outputs"
elif [ -n "$R" ] && [ -n "$nk" ] && [ -f "$R/native.verdict" ] && [ "$(cat "$R/native.key" 2> /dev/null)" = "$nk" ]; then
  cp "$R/native.key" "$R/native.verdict" "$W/"; cat "$W/native.verdict"
elif [ ! -f "$W/prelude.verdict" ]; then bad=1; echo "native   not checked: the prelude's check did not pass"
elif [ -z "$R" ] && [ "$pbuilt" = 1 ]; then
  set -m; bash "$D/native/check.sh" "$W" < /dev/null > "$W/native.out" 2>&1 & nbg=$!; set +m
  exec 3>&1 4>&2 > "$W/after-native.out" 2>&1
elif prelude_build && bash "$D/native/check.sh" "$W" > "$W/native.out" 2>&1; then native_line 0
else native_line 1; fi
# lemmas/: its own check, on the prelude's modules built by prelude/check.sh. With keys, the key of its inputs is
# written beside its verdict: the versions of Lean and of Python, and the name and the bytes of each file the check
# reads (every file of lemmas/ but its README.md, the files of prelude/ and of ternary/ it reads through the prelude's
# modules, and the three files of axioms/ it builds or imports). It is reused as prelude/ is.
# On a run that reuses an earlier run, once a step above has failed, it is not run when it cannot take that run's
# verdict: the run already fails, and its lines above are printed.
lk=""
[ -n "$K" ] && lk=$( { printf '%s\0' "$LEANID" "$(python3 -I -c 'import sys; print(sys.version)' 2>&1)"; cd "$D" && find lemmas prelude ternary \
  axioms/AuditCmd.lean axioms/AuditLemmas.lean axioms/SameLemmas.lean -type f ! -path lemmas/README.md \
  ! -path '*/__pycache__/*' -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum --; } 2> /dev/null | sha256sum | cut -c1-64)
rm -f "$W/lemmas.key" "$W/lemmas.verdict" "$W/lemmas.built"
if [ ! -f "$W/prelude.verdict" ]; then bad=1; echo "lemmas   not checked: the prelude's check did not pass"
elif [ -n "$R" ] && [ -n "$lk" ] && [ -f "$R/lemmas.verdict" ] && [ "$(cat "$R/lemmas.key" 2> /dev/null)" = "$lk" ]; then
  cp "$R/lemmas.key" "$R/lemmas.verdict" "$W/"; cat "$W/lemmas.verdict"; take_build lemmas "$lk" && lbuilt=1
elif [ -n "$R" ] && [ "$bad" -ne 0 ]; then echo "lemmas   not checked: a step above failed on a run that reuses an earlier run's outputs"
elif prelude_build && bash "$D/lemmas/check.sh" "$W" > "$W/lemmas.out" 2>&1 && tail -1 "$W/lemmas.out" | grep -qx 'LEMMAS: ALL GOOD'; then
  lbuilt=1; echo "lemmas   $(grep -E '^counts: ' "$W/lemmas.out" | sed 's/^counts: //') (lemmas/check.sh)" > "$W/lemmas.verdict"
  [ -n "$lk" ] && echo "$lk" > "$W/lemmas.key" && echo "$lk" > "$W/lemmas.built"; cat "$W/lemmas.verdict"
else bad=1; echo "FAIL lemmas"; grep -E '^FAIL' "$W/lemmas.out" | head -8; fi
# results/: its own check, on the modules of the prelude and of lemmas/ built before it. With keys, the key of its inputs
# is written beside its verdict: the versions of Lean and of Python, and the name and the bytes of each file the check
# reads (every file of results/ but its README.md, those lemmas/ reads, and the files of axioms/ it builds or imports).
# It is reused as lemmas/ is.
rk=""
[ -n "$K" ] && rk=$( { printf '%s\0' "$LEANID" "$(python3 -I -c 'import sys; print(sys.version)' 2>&1)"; cd "$D" && find results lemmas prelude \
  ternary axioms/AuditCmd.lean axioms/AuditLemmas.lean axioms/AuditResults.lean axioms/SameLemmas.lean \
  -type f ! -path results/README.md ! -path lemmas/README.md ! -path '*/__pycache__/*' -print0 | LC_ALL=C sort -z \
  | xargs -0 -r sha256sum --; } 2> /dev/null | sha256sum | cut -c1-64)
rm -f "$W/results.key" "$W/results.verdict"
if [ ! -f "$W/lemmas.verdict" ]; then bad=1; echo "results  not checked: the check of lemmas/ did not pass"
elif [ -n "$R" ] && [ -n "$rk" ] && [ -f "$R/results.verdict" ] && [ "$(cat "$R/results.key" 2> /dev/null)" = "$rk" ]; then
  cp "$R/results.key" "$R/results.verdict" "$W/"; cat "$W/results.verdict"
elif [ -n "$R" ] && [ "$bad" -ne 0 ]; then echo "results  not checked: a step above failed on a run that reuses an earlier run's outputs"
elif prelude_build && lemmas_build && bash "$D/results/check.sh" "$W" > "$W/results.out" 2>&1 && tail -1 "$W/results.out" | grep -qx 'RESULTS: ALL GOOD'; then
  echo "results  $(grep -E '^counts: ' "$W/results.out" | sed 's/^counts: //') (results/check.sh)" > "$W/results.verdict"
  [ -n "$rk" ] && echo "$rk" > "$W/results.key"; cat "$W/results.verdict"
else bad=1; echo "FAIL results"; grep -E '^FAIL' "$W/results.out" | head -8; fi
if [ -n "$nbg" ]; then
  exec 1>&3 2>&4 3>&- 4>&-
  if wait "$nbg"; then nrc=0; else nrc=1; fi
  nbg=""; native_line "$nrc"
  cat "$W/after-native.out"
fi
# The options: Lean is not told to skip a check. Every `set_option` in a Lean file of the folders built above, the
# sources (but the audits' and the whitelist's own programs), sets an option of
# the linters, `autoImplicit`, `maxRecDepth` or `maxHeartbeats`, none of which changes what Lean's kernel checks; any
# other option (`debug.skipKernelTC` among them) fails the run, whatever line breaks and comments stand before its name.
# The count printed is that of the sources, which does not depend on what earlier runs left in the work folder.
if python3 -I - "$D" "$W" > "$W/options.out" 2>&1 <<'OPTIONS'
import os, re, sys
ok = re.compile(r'(?:linter\.[\w.]+|autoImplicit|maxRecDepth|maxHeartbeats)$')
n, bad = 0, []


def after(text, i):
    """the word that Lean reads next from the place i: white space and comments, which nest, are passed over"""
    depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth, i = depth + 1, i + 2
        elif depth:
            depth, i = (depth - 1, i + 2) if text.startswith('-/', i) else (depth, i + 1)
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text[i].isspace():
            i += 1
        else:
            return re.match(r'\S+', text[i:]).group(0)
    return ''


for top in sys.argv[1:]:
    for root, dirs, files in os.walk(top):
        rel = os.path.relpath(root, top).split(os.sep)
        if rel[0] in ('axioms', 'whitelist', '.lake'):
            dirs[:] = []
            continue
        for f in files:
            if not f.endswith('.lean'):
                continue
            path = os.path.join(root, f)
            text = open(path, encoding='utf-8').read()
            for m in re.finditer(r'\bset_option\b', text):
                option = after(text, m.end())
                n += top == sys.argv[1]
                if not ok.match(option):
                    bad.append('%s:%d: set_option %s' % (path, text.count('\n', 0, m.start()) + 1, option))
for b in bad[:12]:
    print('FAIL options', b)
print('options  %d settings of options in the sources, %d outside the linters, autoImplicit, maxRecDepth and '
      'maxHeartbeats' % (n, len(bad)))
sys.exit(1 if bad else 0)
OPTIONS
then cat "$W/options.out"; else bad=1; cat "$W/options.out"; fi

# The whitelist (whitelist/): on Lean's elaborated terms, every constant of the modules built above, its type, its
# value and every constant it names at every depth, read by `whitelist/Whitelist.lean` and `whitelist/whitelist.py` over
# the trees of `whitelist/kernel.toml`; every failure of a module of derivations must be a line of
# `whitelist/ledger.tsv`, and every line of the ledger met by a failure; every target of `whitelist/targets.tsv` whose
# declaration exists must be a collapse rule with tie premises, none of two letters, with the target's statement;
# every such collapse rule is a line of `whitelist/collapse.tsv`, and every line of it one; and a module of derivations
# imports modules of derivations and Lean's library alone (the fence). With keys, the key of its
# inputs is written beside its verdict: the versions of Lean and of Python, and the name and the bytes of every file
# the steps above read to build those modules and of whitelist/ (but the READMEs). It is reused as results/ is; the
# modules of a folder whose step was reused are copied from the earlier run when that step had the same key, and built
# again here otherwise. With keys, whitelist.py keys each tree's run of Lean by its inputs (--keys), and with
# KERNEL_LEAN_REUSE a tree whose key is the key of that tree in the earlier run takes that run's output (--reuse,
# whitelist.py's header): so a change of the ledger, the targets or the record runs no Lean, and a change of one
# tree's modules runs Lean on the trees that read them alone. A verdict taken from the earlier run brings that run's
# whitelist/ with it, for a later run that reuses this one.
wk=""
[ -n "$K" ] && wk=$( { printf '%s\0' "$LEANID" "$(python3 -I -c 'import sys; print(sys.version)' 2>&1)"; cd "$D" && find whitelist \
  ternary native prelude lemmas results restated axioms statements.py statements.tsv -type f ! -name README.md \
  ! -path '*/__pycache__/*' -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum --; } 2> /dev/null | sha256sum | cut -c1-64)
built() {  # folder, a module its check builds (its name, with no suffix), the key of its step: the modules of that folder
  # in the work folder, built by this run, or copied from the earlier run whose step had the same key (so the same inputs
  # and the same modules), or built by its check now
  local x=$1 m=$2.olean k=$3
  [ -f "$W/$x/$m" ] && return 0
  if [ -n "$R" ] && [ -n "$k" ] && [ "$(cat "$R/$x.key" 2> /dev/null)" = "$k" ] && [ -f "$R/$x/$m" ]; then
    rm -rf "$W/$x" && cp -r "$R/$x" "$W/$x" && return 0
  fi
  bash "$D/$x/check.sh" "$W" > "$W/$x.build.out" 2>&1
}
# restated/: its own check, on the modules of native/, prelude/, lemmas/ and results/ (built here when a step's verdict
# was reused). With keys, the key of its inputs is written beside its verdict: the versions of Lean and of Python, and
# the name and the bytes of every file the steps above read to build those modules and of restated/ (but the READMEs). It
# is reused as results/ is; the whitelist reads its build as it reads theirs.
ek=""
[ -n "$K" ] && ek=$( { printf '%s\0' "$LEANID" "$(python3 -I -c 'import sys; print(sys.version)' 2>&1)"; cd "$D" && find restated \
  ternary native prelude lemmas results axioms statements.py statements.tsv lakefile.toml -type f ! -name README.md \
  ! -path '*/__pycache__/*' -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum --; } 2> /dev/null | sha256sum | cut -c1-64)
rm -f "$W/restated.key" "$W/restated.verdict"
if [ -n "$R" ] && [ "$bad" -ne 0 ]; then echo "restated not checked: a step above failed on a run that reuses an earlier run's outputs"
elif [ ! -f "$W/native.verdict" ] || [ ! -f "$W/results.verdict" ]; then bad=1; echo "restated not checked: the check of native/ or of results/ did not pass"
elif [ -n "$R" ] && [ -n "$ek" ] && [ -f "$R/restated.verdict" ] && [ "$(cat "$R/restated.key" 2> /dev/null)" = "$ek" ]; then
  cp "$R/restated.key" "$R/restated.verdict" "$W/"; cat "$W/restated.verdict"
elif built native NativeSteps "$nk" && built prelude SixRead "$pk" && built lemmas FrameFifths "$lk" && built results GroupRules "$rk" \
  && bash "$D/restated/check.sh" "$W" > "$W/restated.out" 2>&1 && tail -1 "$W/restated.out" | grep -qx 'RESTATED: ALL GOOD'; then
  echo "restated $(grep -E '^counts: ' "$W/restated.out" | sed 's/^counts: //') (restated/check.sh)" > "$W/restated.verdict"
  [ -n "$ek" ] && echo "$ek" > "$W/restated.key"; cat "$W/restated.verdict"
else bad=1; echo "FAIL restated"; grep -E '^FAIL' "$W/restated.out" 2> /dev/null | head -8; fi
rm -f "$W/whitelist.key" "$W/whitelist.verdict"
if [ -n "$R" ] && [ "$bad" -ne 0 ]; then echo "whitelist not checked: a step above failed on a run that reuses an earlier run's outputs"
elif [ ! -f "$W/native.verdict" ] || [ ! -f "$W/results.verdict" ] || [ ! -f "$W/restated.verdict" ]; then bad=1
  echo "whitelist not checked: the check of native/, of results/ or of restated/ did not pass"
elif [ -n "$R" ] && [ -n "$wk" ] && [ -f "$R/whitelist.verdict" ] && [ "$(cat "$R/whitelist.key" 2> /dev/null)" = "$wk" ]; then
  cp "$R/whitelist.key" "$R/whitelist.verdict" "$W/"; cat "$W/whitelist.verdict"
  rm -rf "$W/whitelist"; [ ! -d "$R/whitelist" ] || cp -R "$R/whitelist" "$W/whitelist" 2> /dev/null || rm -rf "$W/whitelist"
elif built native NativeSteps "$nk" && built prelude SixRead "$pk" && built lemmas FrameFifths "$lk" && built results GroupRules "$rk" \
  && built restated RestatedTurns "$ek" && python3 -I "$D/whitelist/whitelist.py" "$D/whitelist/kernel.toml" "$W" "$W/whitelist" --ledger "$D/whitelist/ledger.tsv" \
     --targets "$D/whitelist/targets.tsv" --collapse "$D/whitelist/collapse.tsv" ${K:+--keys} ${R:+--reuse "$R/whitelist"} \
     > "$W/whitelist.out" 2>&1 && tail -1 "$W/whitelist.out" | grep -qx 'WHITELIST ALL GOOD'; then
  grep -E '^whitelist ' "$W/whitelist.out" > "$W/whitelist.verdict"; [ -n "$wk" ] && echo "$wk" > "$W/whitelist.key"
  cat "$W/whitelist.verdict"
else bad=1; echo "FAIL whitelist"; grep -E '^FAIL' "$W/whitelist.out" 2> /dev/null | head -12; fi
# restated/ against the whitelist's own reading: every rule that is a chain over the eleven lines or the nine restated
if [ -f "$W/whitelist/report.tsv" ] && python3 -I "$D/restated/restated.py" "$W/whitelist/report.tsv" > "$W/named.out" 2>&1; then
  cat "$W/named.out"
else bad=1; echo "FAIL restated: the whitelist's reading"; grep -E '^FAIL' "$W/named.out" 2> /dev/null | head -12; fi
# The statements of the other folders (statements.py), on the scans restated/check.sh wrote into WORK/restated-scan,
# after the whitelist, so that a run that changes a statement shows what the whitelist says of it too. With keys, its
# key is restated/'s, whose inputs are the scanned modules' and statements.py and statements.tsv; it is reused as
# restated/ is.
rm -f "$W/statements.key" "$W/statements.verdict"
if [ -n "$R" ] && [ -n "$ek" ] && [ -f "$R/statements.verdict" ] && [ "$(cat "$R/statements.key" 2> /dev/null)" = "$ek" ]; then
  cp "$R/statements.key" "$R/statements.verdict" "$W/"; cat "$W/statements.verdict"
elif [ ! -f "$W/restated-scan/ScanLines.out" ] || [ ! -f "$W/restated-scan/ScanNative.out" ]; then bad=1
  echo "FAIL statements: not checked, restated/check.sh wrote no scan"
elif python3 -I -B "$D/statements.py" "$D/statements.tsv" "$D" "$W/restated-scan/ScanLines.out" \
    "$W/restated-scan/ScanNative.out" > "$W/statements.out" 2>&1; then
  sed 's/^/         /; 1s/^ *statements: /statements /' "$W/statements.out" > "$W/statements.verdict"
  [ -n "$ek" ] && echo "$ek" > "$W/statements.key"; cat "$W/statements.verdict"
else bad=1; echo "FAIL statements"; grep -E '^FAIL' "$W/statements.out" | head -8; fi
# The Palomar entries (palomar/entries.py), read as text against the scans of the same step, and not built. With keys, the
# key is restated/'s with the files of palomar/.
yk=""
[ -n "$ek" ] && yk=$( { printf '%s\0' "$ek"; cd "$D" && find palomar -type f \( -name '*.lean' -o -name '*.json' -o -name '*.py' \) \
  -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum --; } 2> /dev/null | sha256sum | cut -c1-64)
rm -f "$W/entries.key" "$W/entries.verdict"
if [ -n "$R" ] && [ -n "$yk" ] && [ -f "$R/entries.verdict" ] && [ "$(cat "$R/entries.key" 2> /dev/null)" = "$yk" ]; then
  cp "$R/entries.key" "$R/entries.verdict" "$W/"; cat "$W/entries.verdict"
elif python3 -I "$D/palomar/entries.py" "$W/restated-scan/ScanLines.out" "$W/restated-scan/ScanNative.out" \
    "$W/restated-scan/ScanRestated.out" > "$W/entries.out" 2>&1; then
  sed '1s/^/entries  /' "$W/entries.out" > "$W/entries.verdict"
  [ -n "$yk" ] && echo "$yk" > "$W/entries.key"; cat "$W/entries.verdict"
else bad=1; echo "FAIL entries"; tail -8 "$W/entries.out"; fi
echo "theorems: $total, of which the kernel (ternary/): $kernel"
if [ "$bad" -eq 0 ]; then echo "ALL GOOD"; else echo "SOMETHING FAILED"; fi
exit $bad
