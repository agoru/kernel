#!/usr/bin/env bash
# The Lean of the kernel, built and checked. Lean 4.35.0: ~/.lean/lean-4.35.0-linux/bin if present, else `lean` on PATH.
#   lean/check.sh [WORK]
# Every file is a module of Lean's module system (its first line is `module`).
# - `ternary/`, the kernel: written by `emit.py` from its own fixed text (the prelude: the word and the law) and the
#   sources of `modules/`, at the law `modules/kernel.tpp` names; each other law the emitter writes is built too, in
#   the work folder. Its check is the emitter's: every file of `ternary/` is byte for byte what `emit.py` writes, and no
#   other file is there (`emit.py --check`); then Lean builds each file with `ternary/` alone on its path and every
#   `#print axioms` line says "does not depend on any axioms". Every theorem of the kernel says: for every relation
#   `R` on words that holds the rules it names, `R u v`; the relation is a bare variable, and no relation is defined.
#   What the kernel cannot hold (a definition, a hypothesis but the law's rules and the derived rules' premises, which
#   are facts of the same `R`, a recursor, `False`, `Empty`, `Classical`, a type but the word) has no form in the
#   emitter's grammar: no rule here looks for it.
# - `braid/` and `steps/` are written by hand: every file of the two folders is byte for byte the one
#   `frozen.sha256` lists, and no other file is there. The rules below hold too.
# - `braid/`: the ternary law of the dual braid monoid M and its families, over the kernel's word, outside the kernel.
#   The line after `module` is `prelude`, every import is a file of `braid/` or of `ternary/`, the text has no `axiom`,
#   `opaque`, `unsafe`, `extern`, `implemented_by` or `include`, no inductive type but the word of `braid/Letters3`
#   (`Centre.Word`), every theorem is printed and every `#print axioms` line says "does not depend on any axioms".
# - `steps/`: the one-step theorems that `bridge/` imports. The rules of `braid/`, its imports a file of `steps/`,
#   `braid/` or `ternary/`; no file of `ternary/` or `braid/` imports `steps/`.
# - `bridge/`: the free model and the count, read with Lean's core library and inductive types; it imports files of
#   `bridge/`, `ternary/`, `braid/` and `steps/` alone (no module of Lean's library, so no program in its text declares
#   a constant). A bridge file is not `prelude`, says "**A bridge**" in its first `/-! -/` block, and depends on no
#   axiom (not propext, Quot.sound or Classical.choice). Its `Least` (`bridge/Least3`), written by hand, holds the rules
#   of the kernel's law, each as `emit.py --rules` writes it, in its order, and no other; its `Least11`
#   (`bridge/Least11`), written by hand too, holds the eleven lines of `prelude/Prelude.lean`, each word for word with
#   the act of the words for its act, in its order, and no other.
# - `meta/`: the metatheorems, statements about the rules proved with models (no chain concludes a tie, no collapse rule
#   takes it to two letters), read with Lean's core library and inductive types; nothing of the kernel reads them. A
#   file of `meta/` is not `prelude`, says "**A metatheorem**" in its first `/-! -/` block, imports files of `meta/`
#   alone (built with `meta/` alone on its path), and every theorem is printed with no axiom. Its `Lines`
#   (`meta/MetaLines`) holds the eleven lines of `prelude/Prelude.lean`, each field the line of that name word for word,
#   and no other; the one tree of the whitelist's manifest with `meta/` on its path has it alone there and reads it as
#   semantic, so no module of derivations can import it. Its audit, `axioms/AuditMeta.lean`, finds no axiom in any
#   constant of `meta/`, and no theorem that its text declares binding a relation, a predicate or a proposition (read through every
#   definition) that concludes anything but `False`: a statement there in the kernel's form is a denial.
# - `prelude/`: the prelude of eleven lines over a variable sort of words, what it gives, and the kernel's theorems read
#   over it. Its check is its own, `prelude/check.sh`, run here with the command of the audits built below: the kernel's
#   modules written again over a variable sort and built apart, each generated file what its generator writes, every
#   file `module` and `prelude` with no axiom, inductive type, recursor, `Eq`, connective or tactic in its text, the
#   lines of the prelude word for word in each file read over them, and no constant depending on an axiom. Reused as
#   native/ is. Its counts are printed on a line of their own.
# - `native/`: results proved from the kernel's rules in the kernel's form, beside the kernel (steps in place of an
#   induction, laws carried to a frame, readings with Horn rules), over a variable sort of words and a variable act.
#   Its check is its own, `native/check.sh`, run here after prelude/'s on the kernel's modules that prelude/check.sh
#   writes over the same variables: every file is what the generators of `native/` write, is `module` and `prelude`
#   with no definition, inductive type, recursor, constant of the kernel's word, `Eq`, `False` or tactic in its text,
#   imports files of `native/` and those modules alone, and no theorem depends on an axiom.
#   A run that reuses an earlier run's outputs (KERNEL_LEAN_REUSE) takes that run's verdict when the files the check
#   reads are the same. On a run that reuses none, it runs beside the checks of lemmas/ and results/, which read
#   nothing it writes, and its line is printed in its place, before theirs. Its counts are printed on a line of their own.
# - `lemmas/`: the general lemmas over the prelude's rules that name no letter, and their corollaries. Its check is its
#   own, `lemmas/check.sh`, run after prelude/'s on its built modules: each generated file what its generators write,
#   the form of every file, the statement of each corollary that of the kernel's theorem it reads, and no constant
#   depending on an axiom. Reused as native/ is. Its counts are printed on a line of their own.
# - `results/`: the derivations of the article's other results, each over the lines it names. Its check is its own,
#   `results/check.sh`, run after lemmas/'s on its built modules: each generated file what its generator writes (the
#   largest written into the work folder alone and built there), the form of every file, and no constant depending on
#   an axiom. Reused as native/ is. Its counts are printed on a line of their own.
# - `whitelist/`: the whitelist, run last, on every module built above (its README; `whitelist/Whitelist.lean`): a
#   declaration may mention only the sort of words, the act, the letters, the tie, formulas as hypotheses (for
#   a chain, the lines alone), `∀` over words, `→`, and earlier declarations of the same kind, at every depth of its type
#   and its proof; the bridge is read as semantic. Every failure must be a line of `whitelist/ledger.tsv`, every line met by
#   one; the whitelist's own cases are read first. Reused as results/ is.
# Then the audits, which read Lean's environment rather than the text: `axioms/Audit.lean` finds no axiom in any
# constant of `ternary/`, `braid/` and `steps/` and no theorem there that names a recursor, and
# `axioms/AuditBridge.lean` no axiom in any constant of the bridge and no constant declared by the bridge's text whose
# type binds a variable whose type holds a family: a proposition, a predicate or a relation of any arity, read through
# every definition in a type, or held inside an inductive type (a structure's field, a class instance, a pair, `PLift`);
# it reads the types alone (not a definition's value, such as `Least`'s, nor a relation valued in `Bool`), and a result
# is the bridge's by where it is written, whatever its form. The modules built and audited must each be the files of
# their folders. A text that cannot be read (a carriage return, a byte that is not UTF-8) fails the file.
set -uo pipefail
D=$(cd "$(dirname "$0")" && pwd)
W=$(mkdir -p "${1:-/tmp/kernel-lean-check}" && cd "${1:-/tmp/kernel-lean-check}" && pwd)
export PATH="$HOME/.lean/lean-4.35.0-linux/bin:$PATH"
# The store of the runs of Lean (leanmemo.py): KERNEL_LEAN_STORE, by default ~/.cache/kernel-lean-store; set and empty,
# no store. Every run of Lean of this script and of the checks it runs (prelude/, native/, lemmas/, results/, the
# whitelist's command, cases and trees) goes through leanmemo.py, but a step that leanrun or prelude/check.sh takes from
# KERNEL_LEAN_REUSE: a run whose key (its source and the keys of the modules it reads, every depth) is in the store
# takes its messages, its exit code and its files from there, and Lean is not run; any other run is kept there. So a
# run after a change runs Lean on the files the change reaches and on those that read them, whatever work folder ran
# before; the whitelist keeps its rows there module by module (whitelist.py). The store is read by no check: a run of
# Lean taken from it is the run Lean would make, byte for byte. KERNEL_LEAN_WORK names the work folder, which the
# modules' records name their paths by.
export KERNEL_LEAN_STORE=${KERNEL_LEAN_STORE-${XDG_CACHE_HOME:-$HOME/.cache}/kernel-lean-store} KERNEL_LEAN_WORK="$W"
bad=0; total=0; kernel=0; built=""; bbuilt=""; rm -f "$W/scan.tsv"
KMODS="Prelude3 $(python3 -I "$D/emit.py" --order)" \
  || { echo "FAIL emit: modules/kernel.tpp cannot be read"; KMODS=""; bad=1; }
# Every run of Lean goes through leanrun. With KERNEL_LEAN_KEYS=1, or KERNEL_LEAN_REUSE set to the work folder of a
# past run of this script made with keys, each run of Lean writes beside its output the key of its inputs: the
# version of Lean, the name and the bytes of its source, the output it is asked to write, and the name and the bytes of
# every file under the folders of its LEAN_PATH (named relative to the work folder), which hold every module Lean can
# import there but those of Lean itself; the files this script writes beside Lean's output (.out, .scan, .key, .rc) are
# not read by Lean and not in the key. With KERNEL_LEAN_REUSE, a run of Lean whose key is the key of the same step of
# that run takes that run's output (the messages, the exit code and every file Lean wrote for it) and Lean is not run:
# Lean writes the same bytes for the same inputs, so the output is the one Lean would write. A step whose key differs
# has a second key, by the modules it imports: the version of Lean, its LEAN_PATH (named relative to the work folder),
# the name and the bytes of its source, the output it is asked to write, and for each module Lean reads for its imports
# (`lean --deps`, Lean's own resolution of them on that LEAN_PATH) its path, the bytes of each file Lean wrote for it,
# and the second key of the step that wrote them, which covers in turn the modules that step imported; a module of
# Lean's own library is in the version of Lean, and a module from any other place than ternary/, braid/, steps/ and
# bridge/, or whose step has no second key, gives the step none. Lean finds the imports of an imported
# module again on the LEAN_PATH of the step, by the first component of the module's name (a folder or an .olean of
# that name), so no step has a second key while one such name could be found in two places: in two of ternary/,
# braid/, steps/, bridge/ and axioms/ of the work folder, or in one of them and in Lean's own library; each
# name then resolves to one file on any LEAN_PATH that finds it. A step whose second key is the second key of the same
# step of the earlier run takes that run's output the same way: Lean reads no other module, so its inputs are the
# same.
# The key file holds the two keys, one a line. Without either variable nothing is keyed or reused, and every step
# runs Lean. prelude/check.sh, run with these variables in its environment, keys and reuses its own runs of Lean in
# the same way, by the modules each imports (its header).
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
  # is not in ternary/, braid/, steps/ or bridge/ of the work folder, its step has no second key, or a file cannot be
  # read; and none while the first component of a module's name is found in two of ternary/, braid/, steps/, bridge/
  # and axioms/ of the work folder, or in one of them and in Lean's library.
  local src=$1 n=$2 lp=$3 want=$4 deps p s k dup
  [ -n "$PFX" ] || return 1
  dup=$({ printf '%s\n' "$LIBO"; for d in ternary braid steps bridge axioms; do
           if [ -d "$W/$d" ]; then roots "$W/$d" || exit 1; fi; done; } | LC_ALL=C sort | uniq -d) || return 1
  [ -z "$dup" ] || return 1
  deps=$(cd "$src" && LEAN_PATH="$lp" lean --deps "$n.lean" 2> /dev/null) || return 1
  {
    printf 'imports\0%s\0%s\0%s\0%s\0' "$LEANID" "${lp//"$W/"/}" "$n.lean" "$want"
    sha256sum < "$src/$n.lean" || exit 1
    while IFS= read -r p; do
      [ -n "$p" ] || continue
      case $p in "$PFX"/*) continue ;; esac
      case $p in "$W"/ternary/*.olean|"$W"/braid/*.olean|"$W"/steps/*.olean|"$W"/bridge/*.olean) ;;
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
# The emitter's check: every file of ternary/ is what emit.py writes from its fixed text and modules/, and no other
# file is there. It reads emit.py, tpp.py, modules/ and ternary/ alone, and writes nothing.
python3 -I "$D/emit.py" --check > "$W/emit.out" 2>&1; erc=$?
# The scan of a source file: its program, run as `python3 -I - FILE`, prints the header (1 for a module then prelude, 0 for a
# module alone, 2 for no module), the forbidden words, the theorems not printed, the inductive types, the marker, the theorems
# and the imports; a carriage return exits 3, a byte that is not UTF-8 exits 4, each with its message on stderr.
SCAN=$(cat <<'PY'
import re, sys
raw = open(sys.argv[1], 'rb').read()
if b'\r' in raw:   # Python's text mode reads a lone carriage return as a line end, Lean's line comment does not
    print('a carriage return', file=sys.stderr); sys.exit(3)
try:
    t = raw.decode('utf-8')
except UnicodeDecodeError as e:
    print(f'not UTF-8 ({e.reason} at byte {e.start})', file=sys.stderr); sys.exit(4)
lines = [l.strip() for l in t.split('\n')]
after = next((l for l in lines[1:] if l), '')
first = 2 if lines[0] != 'module' else int(after == 'prelude')   # 1: module then prelude; 0: module alone
out, i, depth = [], 0, 0
while i < len(t):
    if t.startswith('/-', i): depth += 1; i += 2; continue
    if depth and t.startswith('-/', i): depth -= 1; i += 2; continue
    if depth: i += 1; continue
    if t.startswith('--', i):
        j = t.find('\n', i); i = len(t) if j < 0 else j; continue
    out.append(t[i]); i += 1
code = ''.join(out)
bad = len(re.findall(r'\b(axiom|opaque|unsafe|extern|implemented_by|include)\b', code))
ind = len(re.findall(r'\binductive\b', code))
WORD = ('inductive Word : Type\n  | A : Word\n  | B : Word\n  | C : Word\n'
        '  | tri : Word \u2192 Word \u2192 Word \u2192 Word\n')
WORDFILE = sys.argv[1].replace('\\', '/').endswith(('/ternary/Prelude3.lean', '/braid/Letters3.lean'))
if WORDFILE and code.count(WORD) == 1 and code.count(WORD + '\n') == 1:
    ind -= 1   # the word, in one of its two files, and a blank line after it: no fifth constructor
thl = re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*theorem\s+(\S+)', code, re.M)
thms = set(thl)
prs = {re.sub(r'^(?:Tristar3|Centre)\.', '', n) for n in re.findall(r'^\s*#print\s+axioms\s+(\S+)', code, re.M)}
head = re.search(r'/-!(.*?)-/', t, re.S)
marker = int(bool(head) and '**A bridge**' in head.group(1)) + 2 * int(bool(head) and '**A metatheorem**' in head.group(1))
imps = [m for line in re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.*)$', code, re.M) for m in line.split()]
print(int(first), bad, len(thms - prs), ind, marker, len(thl), ','.join(imps) or '-')
PY
)
# Every source file of the four folders is scanned in one run of Python, each with that program in a namespace of its
# own and its argument the file, as `python3 -I - FILE` would run it: what it prints, its message and its exit code
# (0, the code of sys.exit, or 1 with the traceback for any other exception) are written beside its output in the work
# folder (DIR/STEM.scanrow.out, DIR/STEM.scan, DIR/STEM.scan.rc), and run reads them. Files of an earlier run are
# removed first, so a scan that did not run leaves none, and the file then fails closed.
for x in ternary braid steps bridge meta; do
  mkdir -p "$W/$x"; rm -f "$W/$x/"*.scanrow.out "$W/$x/"*.scan "$W/$x/"*.scan.rc
done
python3 -I - "$W" "$SCAN" "$D"/ternary/*.lean "$D"/braid/*.lean "$D"/steps/*.lean "$D"/bridge/*.lean "$D"/meta/*.lean <<'PY'
import contextlib, io, os, sys, traceback
w, program = sys.argv[1], sys.argv[2]
code = compile(program, '<stdin>', 'exec')
for path in sys.argv[3:]:
    if not os.path.isfile(path):
        continue                       # a glob that matched nothing
    stem = os.path.join(w, os.path.basename(os.path.dirname(path)), os.path.basename(path)[:-len('.lean')])
    out, err, rc = io.StringIO(), io.StringIO(), 0
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        sys.argv = ['-', path]
        try:
            exec(code, {'__name__': '__main__'})
        except SystemExit as e:
            if e.code is None:
                rc = 0
            elif isinstance(e.code, int):
                rc = e.code
            else:
                print(e.code, file=sys.stderr); rc = 1
        except BaseException:
            traceback.print_exc(); rc = 1
    with open(stem + '.scanrow.out', 'w') as fh: fh.write(out.getvalue())
    with open(stem + '.scan', 'w') as fh: fh.write(err.getvalue())
    with open(stem + '.scan.rc', 'w') as fh: fh.write('%d\n' % rc)
PY
run() {  # folder, file stem
  local dir=$1 n=$2 out rc a o p t f x u i k m lp imp sc se
  mkdir -p "$W/$dir"; out="$W/$dir/$n.out"
  case $dir in
    bridge) lp="$W/bridge:$W/steps:$W/braid:$W/ternary" ;;
    meta) lp="$W/meta" ;;
    steps) lp="$W/steps:$W/braid:$W/ternary" ;;
    braid) lp="$W/braid:$W/ternary" ;;
    *) lp="$W/$dir" ;;
  esac
  leanrun "$out" "$D/$dir" "$n" "$lp" "$W/$dir/$n.olean"; rc=$?
  a=$(grep -c "does not depend on any axioms" "$out"); o=$(grep -vc "does not depend on any axioms" "$out")
  p=$(grep -cE "^[[:space:]]*#print axioms" "$D/$dir/$n.lean")
  if [ "$dir" = ternary ]; then   # the kernel: written by emit.py, its check is the emitter's; here Lean and the axioms
    t=$p; kernel=$((kernel + t)); total=$((total + t)); built="$built $n"
    printf '%s\t%s\t%s\n' "$dir" "$n" "$t" >> "$W/scan.tsv"
    printf '%-8s %-12s exit %s, %3s theorems, %3s with no axiom, %s other lines\n' "$dir" "$n" "$rc" "$t" "$a" "$o"
    if [ "$rc" -ne 0 ] || [ "$o" -ne 0 ] || [ "$a" -ne "$p" ]; then bad=1; echo "FAIL $dir/$n"; tail -5 "$out"; fi
    return
  fi
  local sok=1
  sc=$(cat "$W/$dir/$n.scanrow.out" 2> /dev/null); se=$(cat "$W/$dir/$n.scan.rc" 2> /dev/null)
  case $se in ''|*[!0-9]*) se=9 ;; esac   # no scan, or not an exit code: the file fails closed
  read -r f x u i k t m <<< "$sc"
  if [ "$se" -ne 0 ] || ! [[ "$f $x $u $i $k $t" =~ ^[0-9]+\ [0-9]+\ [0-9]+\ [0-9]+\ [0-9]+\ [0-9]+$ ]] || [ -z "${m:-}" ] \
    || ! [[ "$a $o $p" =~ ^[0-9]+\ [0-9]+\ [0-9]+$ ]]; then   # the scan fails closed: the file fails, the text tests are skipped
    bad=1; sok=0; echo "FAIL $dir/$n: the scan of the text failed: $(tr '\n' ' ' < "$W/$dir/$n.scan" | head -c 300)"
    t=0
  fi
  printf '%s\t%s\t%s\n' "$dir" "$n" "$t" >> "$W/scan.tsv"
  total=$((total + t))
  if [ "$dir" = bridge ]; then bbuilt="$bbuilt $n"; elif [ "$dir" = meta ]; then mbuilt="$mbuilt $n"; metan=$((metan + t))
  else built="$built $n"; fi
  [ "$dir" = braid ] && braidn=$((braidn + t))
  if [ "$sok" -eq 0 ]; then
    if [ "$rc" -ne 0 ]; then echo "FAIL $dir/$n: Lean exits $rc"; tail -5 "$out"; fi
    return
  fi
  printf '%-8s %-12s exit %s, %3s theorems, %3s printed, %3s with no axiom, %s forbidden words, %s other lines\n' \
    "$dir" "$n" "$rc" "$t" "$p" "$a" "$x" "$o"
  if [ "$f" -eq 2 ]; then bad=1; echo "FAIL $dir/$n: the first line is not module"; fi
  if [ "$dir" != bridge ] && [ "$dir" != meta ] && [ "$f" -eq 0 ]; then bad=1; echo "FAIL $dir/$n: the line after module is not prelude"; fi
  if [ "$dir" != bridge ] && [ "$dir" != meta ] && [ "$m" != - ]; then
    for imp in ${m//,/ }; do
      if [ -f "$D/$dir/$imp.lean" ] || [ -f "$D/ternary/$imp.lean" ] \
        || { [ "$dir" = steps ] && [ -f "$D/braid/$imp.lean" ]; }; then :
      else bad=1; echo "FAIL $dir/$n: imports $imp, which is not a file of $dir/$( [ "$dir" = braid ] && echo ' or ternary/' || echo ', braid/ or ternary/')"; fi
    done
  fi
  if [ "$dir" = bridge ] && [ "$m" != - ]; then   # no import of Lean's library, so no program declares a constant
    for imp in ${m//,/ }; do
      if [ -f "$D/bridge/$imp.lean" ] || [ -f "$D/steps/$imp.lean" ] || [ -f "$D/braid/$imp.lean" ] || [ -f "$D/ternary/$imp.lean" ]; then :
      else bad=1; echo "FAIL $dir/$n: imports $imp, which is not a file of bridge/, steps/, braid/ or ternary/"; fi
    done
  fi
  if [ "$dir" = bridge ] && { [ "$f" -eq 1 ] || [ "$k" -ne 1 ]; }; then
    bad=1; echo "FAIL $dir/$n: a bridge file starts with prelude, or its header does not say it is a bridge"; fi
  if [ "$dir" = meta ] && [ "$m" != - ]; then   # the metatheorems read no folder but their own, nor Lean's library
    for imp in ${m//,/ }; do
      if [ -f "$D/meta/$imp.lean" ]; then :
      else bad=1; echo "FAIL $dir/$n: imports $imp, which is not a file of meta/"; fi
    done
  fi
  if [ "$dir" = meta ] && { [ "$f" -eq 1 ] || [ "$k" -ne 2 ]; }; then
    bad=1; echo "FAIL $dir/$n: a file of meta/ starts with prelude, or its header does not say it is a metatheorem"; fi
  if [ "$rc" -ne 0 ] || [ "$o" -ne 0 ] || [ "$x" -ne 0 ] || [ "$a" -ne "$p" ]; then bad=1; echo "FAIL $dir/$n"; tail -5 "$out"; fi
  if [ "$u" -ne 0 ]; then bad=1; echo "FAIL $dir/$n: $u theorems not printed"; fi
  if [ "$dir" != bridge ] && [ "$dir" != meta ] && [ "$i" -ne 0 ]; then bad=1; echo "FAIL $dir/$n: declares an inductive type other than the word"; fi
}
# The pinned folders: the files of braid/ and steps/ are those frozen.sha256 lists, each with its pinned hash.
if python3 -I - "$D" <<'PY'
import hashlib, os, re, sys
d = sys.argv[1]
pin, ok = {}, True
for line in open(os.path.join(d, 'frozen.sha256'), encoding='utf-8'):
    m = re.fullmatch(r'([0-9a-f]{64})  ((?:braid|steps)/[^/\s]+)\n', line)
    if not m or m.group(2) in pin:
        print(f'FAIL frozen frozen.sha256: the line {line.rstrip()!r} is not a hash and a file of a frozen folder, once')
        ok = False; continue
    pin[m.group(2)] = m.group(1)
have = {f'{x}/{n}' for x in ('braid', 'steps') for n in os.listdir(os.path.join(d, x))}
for f in sorted(have - set(pin)):
    print(f'FAIL frozen {f}: a file of a frozen folder that frozen.sha256 does not pin'); ok = False
for f in sorted(set(pin) - have):
    print(f'FAIL frozen {f}: pinned by frozen.sha256 and not there'); ok = False
for f in sorted(have & set(pin)):
    p = os.path.join(d, f)
    if not os.path.isfile(p) or hashlib.sha256(open(p, 'rb').read()).hexdigest() != pin[f]:
        print(f'FAIL frozen {f}: not the bytes frozen.sha256 pins'); ok = False
if ok:
    print(f'frozen   braid/ and steps/: {len(pin)} files, each byte for byte the one frozen.sha256 pins')
sys.exit(0 if ok else 1)
PY
then :; else bad=1; fi
if [ "$erc" -eq 0 ]; then cat "$W/emit.out"
else bad=1; cat "$W/emit.out"; grep -q FAIL "$W/emit.out" || echo "FAIL emit: emit.py --check exits $erc"; fi
# The bridge's `Least` (bridge/Least3) is written by hand: its rules must be the tree's law as emit.py writes it
# (`emit.py --rules`), each hypothesis over `R` (and over a map's relation, at a law that writes one) on a line of its
# own, in the prelude's order, and no other.
python3 -I "$D/emit.py" --rules > "$W/rules.out" 2> "$W/rules.err"; rrc=$?
if python3 -I - "$D/bridge/Least3.lean" "$W/rules.out" "$rrc" <<'PY'
import re, sys
f, rules, rc = sys.argv[1:4]
try:
    t = open(f, encoding='utf-8').read()
    want = open(rules, encoding='utf-8').read().split('\n')
except (OSError, UnicodeDecodeError) as e:
    print(f'FAIL least bridge/Least3: cannot be read beside the rules of emit.py ({e})'); sys.exit(1)
if rc != '0' or want[-1] != '' or len(want) < 2:
    print(f'FAIL least: emit.py --rules exits {rc} or writes no rules'); sys.exit(1)
want = want[:-1]
heads = re.findall(r'^def Least\b.*$', t, re.M)
rels = ' '.join(['R'] + list(dict.fromkeys(re.findall(r'\u03a6\w+', '\n'.join(want)))))   # R, then each map's relation
m = re.findall(r'^def Least \(x y z : Word\) \(u v : Word\) : Prop :=\n  \u2200 \(' + rels
               + r' : Word \u2192 Word \u2192 Prop\),\n((?:    \(.*\) \u2192\n)*)    R u v\n', t, re.M)
if len(heads) != 1 or len(m) != 1:
    print('FAIL least bridge/Least3: no one definition of Least, every relation on words (with the maps\' relations of '
          'the law, if it writes any) that holds its rules, one a line')
    sys.exit(1)
have = [l[len('    ('):-len(') \u2192')] for l in m[0].split('\n')[:-1]]
if have != want:
    i = next((i for i, (a, b) in enumerate(zip(have, want)) if a != b), min(len(have), len(want)))
    print(f'FAIL least bridge/Least3: the rules of Least are not the tree\'s law as emit.py writes it '
          f'({len(have)} rules, {len(want)} in the law; rule {i + 1} is the first that differs)')
    sys.exit(1)
print(f'least    bridge/Least3: Least holds the {len(want)} rules of the tree\'s law, each as emit.py writes it, in its order')
PY
then :; else bad=1; fi
braidn=0; metan=0; mbuilt=""
for n in $KMODS; do run ternary "$n"; done
# The other laws the emitter writes, beside the tree's (modules/kernel.tpp): each is built here too, from the same
# sources, and must build with no axiom, in the work folder.
rm -rf "$W/alt-src"; mkdir -p "$W/alt-src"
if python3 -I "$D/emit.py" --alt "$W/alt-src" > "$W/alt.out" 2>&1; then
  while read -r law mods; do
    [ -n "$law" ] || continue
    mkdir -p "$W/alt/$law"; at=0; ab=0
    for n in $mods; do
      leanrun "$W/alt/$law/$n.out" "$W/alt-src/$law" "$n" "$W/alt/$law" "$W/alt/$law/$n.olean"; rc=$?
      a=$(grep -c "does not depend on any axioms" "$W/alt/$law/$n.out"); o=$(grep -vc "does not depend on any axioms" "$W/alt/$law/$n.out")
      p=$(grep -cE "^#print axioms" "$W/alt-src/$law/$n.lean"); at=$((at + p))
      if [ "$rc" -ne 0 ] || [ "$o" -ne 0 ] || [ "$a" -ne "$p" ]; then ab=1; bad=1; echo "FAIL alt $law/$n"; tail -5 "$W/alt/$law/$n.out"; fi
    done
    [ "$ab" -eq 0 ] && echo "alt      the law $law, not the tree's: $(echo $mods | wc -w) files, $at theorems, each with no axiom"
  done < "$W/alt.out"
else bad=1; echo "FAIL alt: emit.py --alt exits nonzero"; cat "$W/alt.out"; fi
for n in Tri3 NF3 Move3 Pairs3 Cube3 Twelve3 Levels3 Posits3 Twist3 Letters3 Centre3 Turn3 Norm3 Read3 Rung3 Nest3; do run braid "$n"; done
for n in NF3Steps Move3Steps Pairs3Steps; do run steps "$n"; done
for n in OStr Free3 Insert3 Count3 String3 Least3 Path3 Q6Cancel Q6Model Q6Count Q6Free Least11 MergeInj Q6Number Group0 Endo Solvable Amalgam Quandle Premise Invariant Scales Three Perms; do run bridge "$n"; done
for n in MetaLines MetaAffine MetaTower MetaJoin MetaPulls MetaPerm Meta882 MetaLengths MetaTheta MetaMate MetaThetaP MetaSecond MetaCox MetaEngine MetaNoFree MetaChi MetaSheets MetaRoles MetaFour MetaEuler; do run meta "$n"; done
mkdir -p "$W/axioms"; LP="$W/axioms:$W/ternary:$W/braid:$W/steps:$W/bridge"
# AuditCmd, the command of the audits, imports Lean alone: it is built with no folder of the kernel on its LEAN_PATH,
# so a change to the kernel leaves its inputs unchanged
if leanrun "$W/auditcmd.out" "$D/axioms" AuditCmd "$W/axioms" "$W/axioms/AuditCmd.olean" \
  && leanrun "$W/audit.out" "$D/axioms" Audit "$LP" \
  && leanrun "$W/auditbr.out" "$D/axioms" AuditBridge "$LP" \
  && leanrun "$W/auditmeta.out" "$D/axioms" AuditMeta "$W/axioms:$W/meta"; then
  echo "audit    every constant of ternary/, braid/ and steps/: no axiom, no recursor named by a theorem"
  echo "audit    every constant of the bridge: no axiom; none that its text declares binds a variable whose type holds a family"
  echo "audit    every constant of meta/: no axiom; every theorem that its text declares binding a family concludes False"
else bad=1; echo "FAIL audit"; cat "$W/auditcmd.out"
  grep -hE "AXIOM|RECURSOR|BOUND FAMILY|POSITIVE FORM|error" "$W/audit.out" "$W/auditbr.out" "$W/auditmeta.out" 2> /dev/null | head -20; fi
if python3 -I - "$D" "$W" "$built" "$bbuilt" "$mbuilt" <<'PY'
import glob, os, re, sys
d, w, built, bbuilt, mbuilt = sys.argv[1], sys.argv[2], set(sys.argv[3].split()), set(sys.argv[4].split()), set(sys.argv[5].split())
def stems(*folders):
    return {os.path.basename(p)[:-len('.lean')] for f in folders for p in glob.glob(os.path.join(d, f, '*.lean'))}
files, bfiles, mfiles = stems('ternary', 'braid', 'steps'), stems('bridge'), stems('meta')
def read(outs, tail):  # the modules that Lean's audit reported, from its output, not from the text of the audit files
    got = set()
    for o in outs:
        if not os.path.exists(os.path.join(w, o)): continue
        for m in re.findall(r'audit \[([^\]]*)\]: \d+ constants, ' + tail, open(os.path.join(w, o)).read(), re.M):
            got |= set(m.replace(',', ' ').split())
    return got
audited = read(('audit.out',), r'no axiom, no recursor named by a theorem')
baudited = read(('auditbr.out',), r"no axiom; \d+ declared by the text, none binds a variable whose type holds a family\s*$")
maudited = read(('auditmeta.out',), r"no axiom; \d+ theorems declared by the text, each that binds a family concludes False\s*$")
ok = True
for name, got, want, where in (('built', built, files, 'ternary/, braid/ and steps/'),
                               ('audited', audited, files, 'ternary/, braid/ and steps/'),
                               ('built', bbuilt, bfiles, 'bridge/'), ('audited', baudited, bfiles, 'bridge/'),
                               ('built', mbuilt, mfiles, 'meta/'), ('audited', maudited, mfiles, 'meta/')):
    if got != want:
        ok = False
        print(f'FAIL the modules {name} are not the files of {where}: '
              f'missing {sorted(want - got)}, not a file {sorted(got - want)}')
sys.exit(0 if ok else 1)
PY
then echo "modules  every file of ternary/, braid/, steps/, bridge/ and meta/ built and audited"
else bad=1; fi
# prelude/: its own check, with the command of the audits built above. With keys, the key of its inputs is written
# beside its verdict: the version of Lean and that of Python, which runs the generators, and the name and the bytes of
# each file the check reads (every file of prelude/ but its README.md: the check, the generators and the texts they read, the Lean; the Lean of ternary/, which
# gen_kernel.py writes again over a variable sort; and the four files of axioms/ it builds or imports). It is reused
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
# The metatheorems' `Lines` (meta/MetaLines) is the prelude: its fields are the eleven lines of prelude/Prelude.lean, each
# with the name and the statement of its line, word for word (spaces aside), in its order, and no other. So is the
# bridge's `Least11` (bridge/Least11): its hypotheses are the statements of those lines, read at the act of the words
# (`Word.tri` for `tri`), in their order, and no other. And the manifest
# of the whitelist has meta/ on the path of one tree alone, alone on that path, read as semantic, with no module of
# derivations: none can import a file of meta/. It runs after the prelude's step, so that a change of the prelude fails
# there first, and it reads text alone, so it runs on every run.
if python3 -I - "$D/prelude/Prelude.lean" "$D/meta/MetaLines.lean" "$D/whitelist/kernel.toml" "$D/bridge/Least11.lean" <<'PY'
import re, sys, tomllib
pre, ml, man, lst = sys.argv[1:5]
try:
    p = open(pre, encoding='utf-8').read()
    m = open(ml, encoding='utf-8').read()
    b11 = open(lst, encoding='utf-8').read()
    with open(man, 'rb') as fh:
        trees = tomllib.load(fh).get('tree', [])
except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
    print(f'FAIL meta: prelude/Prelude.lean, meta/MetaLines.lean, bridge/Least11.lean or the manifest cannot be read ({e})'); sys.exit(1)
i, j = p.find('\n-- carrier'), p.find('\nend TriStar')
body = '\n'.join(l for l in p[i:j].split('\n') if not l.strip().startswith('--')) if 0 <= i < j else ''
want, k = [], 0
while (k := body.find('(', k)) >= 0:   # each binder `(name : statement)`, its parentheses balanced
    d = 0
    for e in range(k, len(body)):
        d += {'(': 1, ')': -1}.get(body[e], 0)
        if d == 0: break
    b = re.fullmatch(r'\((\w+) : (.*)\)', body[k:e + 1], re.S)
    if b: want.append((b.group(1), ' '.join(b.group(2).split())))
    k = e + 1
s = re.search(r'^structure Lines \{Word : Type\} \(tri : Word \u2192 Word \u2192 Word \u2192 Word\) \(F B T : Word\) '
              r'\(K : Word \u2192 Word \u2192 Prop\) : Prop where\n((?:  .*\n)*)', m, re.M)
have = [(f.group(1), ' '.join(f.group(2).split())) for f in re.finditer(r'^  (\w+) : (.*)$', s.group(1), re.M)] if s else []
ok = True
if len(want) != 11:
    print(f'FAIL meta: prelude/Prelude.lean writes {len(want)} lines where eleven are read'); ok = False
elif have != want:
    n = next((n for n, (a, b) in enumerate(zip(have, want)) if a != b), min(len(have), len(want)))
    print(f'FAIL meta meta/MetaLines: the fields of Lines are not the eleven lines of the prelude, word for word, in its '
          f'order ({len(have)} fields; field {n + 1} is the first that differs)'); ok = False
q = re.findall(r'^def Least11 \(F B T : Word\) \(u v : Word\) : Prop :=\n  \u2200 \(K : Word \u2192 Word \u2192 Prop\),\n'
               r'((?:    \(.*\) \u2192\n)*)    K u v\n', b11, re.M)
rules = [' '.join(l[len('    ('):-len(') \u2192')].split()).replace('Word.tri', 'tri') for l in q[0].split('\n')[:-1]] \
    if len(q) == 1 and len(re.findall(r'^def Least11\b', b11, re.M)) == 1 else []
if len(want) == 11 and rules != [s for _, s in want]:
    n = next((n for n, (a, b) in enumerate(zip(rules, want)) if a != b[1]), min(len(rules), len(want)))
    print(f'FAIL least11 bridge/Least11: the rules of Least11 are not the eleven lines of the prelude, word for word, in '
          f'its order ({len(rules)} rules; rule {n + 1} is the first that differs)'); ok = False
on = [t for t in trees if any(x == 'meta' or x.startswith('meta/') for x in t.get('path', []))]
if len(on) != 1 or on[0].get('path') != ['meta'] or on[0].get('gated') or on[0].get('semantic') != ['meta/*.olean']:
    print('FAIL meta whitelist/kernel.toml: meta/ is not on the path of one tree alone, alone there, read as semantic '
          'with no gated module'); ok = False
if ok:
    print('least11  bridge/Least11: Least11 holds the eleven lines of the prelude, each word for word, in its order')
    print('meta     meta/MetaLines: Lines holds the eleven lines of the prelude, each word for word, in its order; the '
          'whitelist reads meta/ on one tree alone, as semantic')
sys.exit(0 if ok else 1)
PY
then :; else bad=1; fi
# native/: its own check, on the kernel's modules over a variable sort that prelude/check.sh builds (built here when
# prelude/'s verdict was reused). With keys, the key of its inputs is written beside its verdict: the version of Lean,
# and the name and the bytes of each file the check reads (every file of native/ but its README.md: the check, the
# generator and the texts it reads, the exact checks, the Lean; the Lean of ternary/, which the generator reads and
# which prelude/gen_kernel.py writes again over a variable sort; the Lean of braid/, whose theorems gen_braid.py reads
# to restate them at M's law; every file of prelude/ but its README.md, whose check writes and builds those modules for
# Lean to import; emit.py with tpp.py, which gen.py and gencarry.py read for the law's text; and the scan of the
# theorems that the readings over the lines are written from, axioms/ScanForms.lean and axioms/ScanNative.lean).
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
[ -n "$K" ] && nk=$( { printf '%s\0' "$LEANID"; cd "$D" && find native ternary braid prelude emit.py tpp.py \
  axioms/ScanForms.lean axioms/ScanNative.lean -type f \
  ! -path native/README.md ! -path prelude/README.md ! -path '*/__pycache__/*' -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum --; } 2> /dev/null | sha256sum | cut -c1-64)
rm -f "$W/native.key" "$W/native.verdict" "$W/after-native.out"
native_line() {  # 0 when native/check.sh passed, else 1: its line, and its verdict (with its key) when it passed
  if [ "$1" = 0 ]; then
    echo "native   $(grep -E '^axioms: ' "$W/native.out" | sed 's/^axioms: //'); read over the lines: $(grep -E \
      '^readings over the lines: ' "$W/native.out" | sed 's/^readings over the lines: //'), and its exact checks (native/check.sh)" \
      > "$W/native.verdict"
    [ -n "$nk" ] && echo "$nk" > "$W/native.key"; cat "$W/native.verdict"
  else bad=1; echo "FAIL native"; tail -8 "$W/native.out"; fi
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
# modules, native/NativeCubeShell.lean, and the three files of axioms/ it builds or imports). It is reused as prelude/ is.
# On a run that reuses an earlier run, once a step above has failed, it is not run when it cannot take that run's
# verdict: the run already fails, and its lines above are printed.
lk=""
[ -n "$K" ] && lk=$( { printf '%s\0' "$LEANID" "$(python3 -I -c 'import sys; print(sys.version)' 2>&1)"; cd "$D" && find lemmas prelude ternary \
  native/NativeCubeShell.lean axioms/AuditCmd.lean axioms/AuditLemmas.lean axioms/SameLemmas.lean -type f ! -path lemmas/README.md \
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
  ternary native/NativeCubeShell.lean axioms/AuditCmd.lean axioms/AuditLemmas.lean axioms/AuditResults.lean axioms/SameLemmas.lean \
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
# The whitelist (whitelist/): on Lean's elaborated terms, every constant of the modules built above, its type, its
# value and every constant it names at every depth, read by `whitelist/Whitelist.lean` and `whitelist/whitelist.py` over
# the trees of `whitelist/kernel.toml`; every failure of a module of derivations must be a line of
# `whitelist/ledger.tsv`, and every line of the ledger met by a failure; every target of `whitelist/targets.tsv` whose
# declaration exists must be a collapse rule with tie premises, none of two letters, with the target's statement;
# every such collapse rule is a line of `whitelist/collapse.tsv`, and every line of it one. With keys, the key of its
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
  ternary braid steps bridge meta native prelude lemmas results axioms modules emit.py tpp.py -type f ! -name README.md \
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
rm -f "$W/whitelist.key" "$W/whitelist.verdict"
if [ -n "$R" ] && [ "$bad" -ne 0 ]; then echo "whitelist not checked: a step above failed on a run that reuses an earlier run's outputs"
elif [ ! -f "$W/native.verdict" ] || [ ! -f "$W/results.verdict" ]; then bad=1; echo "whitelist not checked: the check of native/ or of results/ did not pass"
elif [ -n "$R" ] && [ -n "$wk" ] && [ -f "$R/whitelist.verdict" ] && [ "$(cat "$R/whitelist.key" 2> /dev/null)" = "$wk" ]; then
  cp "$R/whitelist.key" "$R/whitelist.verdict" "$W/"; cat "$W/whitelist.verdict"
  rm -rf "$W/whitelist"; [ ! -d "$R/whitelist" ] || cp -R "$R/whitelist" "$W/whitelist" 2> /dev/null || rm -rf "$W/whitelist"
elif built native NativeCubeShell "$nk" && built prelude SixRead "$pk" && built lemmas FrameFifths "$lk" && built results Mirror3 "$rk" \
  && python3 -I "$D/whitelist/whitelist.py" "$D/whitelist/kernel.toml" "$W" "$W/whitelist" --ledger "$D/whitelist/ledger.tsv" \
     --targets "$D/whitelist/targets.tsv" --collapse "$D/whitelist/collapse.tsv" ${K:+--keys} ${R:+--reuse "$R/whitelist"} \
     > "$W/whitelist.out" 2>&1 && tail -1 "$W/whitelist.out" | grep -qx 'WHITELIST ALL GOOD'; then
  grep -E '^whitelist ' "$W/whitelist.out" > "$W/whitelist.verdict"; [ -n "$wk" ] && echo "$wk" > "$W/whitelist.key"
  cat "$W/whitelist.verdict"
else bad=1; echo "FAIL whitelist"; grep -E '^FAIL' "$W/whitelist.out" 2> /dev/null | head -12; fi
echo "theorems: $total, of which the kernel (ternary/): $kernel; braid/: $braidn; meta/: $metan"
if [ "$bad" -eq 0 ]; then echo "ALL GOOD"; else echo "SOMETHING FAILED"; fi
exit $bad
