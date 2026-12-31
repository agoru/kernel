"""The whitelist, run on built Lean modules: the driver of the command `#whitelist` (Whitelist.lean).

    python3 -I whitelist.py MANIFEST ROOT WORK [--ledger LEDGER] [--write-ledger LEDGER] [--targets TARGETS]
                            [--collapse COLLAPSE] [--write-collapse COLLAPSE] [--keys] [--reuse EARLIER]

MANIFEST, a TOML file, names the trees to read. Each tree is one environment of Lean: `path`, the folders of its
LEAN_PATH, and `gated` and `semantic`, globs of the `.olean` files of the modules it reads, every path relative to
ROOT (the folder where the modules were built); `exclude`, globs of files the globs above match and that are no module to
read (a command that imports Lean); `laws`, the names of gated constants of the tree, each a law derived from the
lines (a CHAIN, or a RULE whose premises beyond the lines are ties), by which a premise beyond the lines that is no tie
may be derived in one application (Whitelist.lean). Every glob must match a file, and a module may be named once in a
tree.

WORK is a folder for its own files: the command, built there from Whitelist.lean beside this script, and for each tree a
file that imports the command and the modules and runs it (a file that is not a module of Lean's module system, so it
reads the proofs of modules and of plain files alike), Lean's output, and `WORK/report.tsv`: one row per constant of
every module read, its tree, module, name, verdict, categories, marks, reasons and the statement of a collapse rule. A module listed as semantic
has its constants reported with the verdict SEMANTIC, whatever the command says: a model, a countermodel, a separation
or a count is read there.

The fence: a gated module imports gated modules, of its tree or of another, and Lean's own library, and nothing else
(`fence` below, on the row of imports that Lean prints for each module, followed at every depth on the tree's own path). A
module is its folder and its name; one that some tree reads as semantic, or that no tree reads, is not gated. A constant
can be named only where its module is imported, at some depth, so no chain and no rule of a gated module uses a
declaration of a semantic module, whether the declaration would pass or not. A module that Lean would read from another
folder than the one the manifest names it in, since a folder before it on the path, or the command's own folder, holds
one of that name, fails the run (`misplaced`): it would not be read at all.
`[fence]` in the manifest names the folders that are external to the kernel (`external`): no tree may read a module of
one as gated.

The ledger (TSV: module, declaration or `*`, root cause) lists the failures of the gated modules: a FAIL of a gated
module passes when each of its root causes is a line of the ledger for its declaration or for `*` of its module. Every
line of the ledger must be met by a failure. With `--write-ledger`, the ledger of the failures found is written there
(the lines of a module whose every constant fails written once, for `*`); given with `--ledger`, a line written that is
not in the given ledger fails, and so does a count of a module the given ledger counts no failure of, or a count larger
than the given one. With `--targets`, the targets (TSV: module, declaration, statement) are read: a collapse rule of
that declaration with that statement proves the target (TARGET), unless it is marked nested, letter-premise,
fourth-letter (its exchanges at more than three letters, premises beyond the lines), letter-context
(a premise that ties two letters put in a context that the pulls take off, given its other premises) or letter-names
(its three letters not bound as F, B and T, at which a target's statement reads the exchanges it leaves out). With
`--collapse`, the record of the collapse rules (TSV: folder/module, declaration, statement) must hold one line for each
rule of a gated module marked collapse and neither nested nor letter-premise, with the statement printed for it, and no
other line; `--write-collapse` writes that record. The record lists every statement printed in collapse form, those that
may prove a target among them, read with no build.
The whitelist's own cases (Cases.lean, CasesNext.lean, cases.tsv beside this script) are read on every run, before any
tree, and a case not read as written fails the run there: a command that misreads its own cases reads no module. The
fence is tried on the two files there: it must let CasesNext import Cases when both are gated, and refuse it when Cases
is not. It is tried too on an import that crosses it at the second step, by a name that another folder holds, and on a
module with the name of one of the command's.

The three claims (`claims` below), which the article's appendix on the formalization makes of the modules read, are
read on the rows of every tree, gated and semantic alike, whatever the ledger says: (1) no theorem takes a tie as a
premise and concludes anything else: every constant is a CHAIN, a RULE, a TARGET, a named word or a named formula, so
every theorem ends in a tie; (2) no theorem uses a recursor, and nothing is an inductive type: no constant is, or names
at any depth, an inductive type, a constructor or a recursor (the category `induction`); (3) no module uses Lean's
core library: each imports modules read by the trees, and nothing else. A claim that does not hold fails the run. The
claims are tried first on CasesClaims.lean beside this script, which holds one case of each: each claim must find its
case there, and (2) must not find the case of (1).

With `--keys`, each tree's run of Lean writes beside its output (`WORK/<tree>/WhitelistRun.out`) its exit code
(`WhitelistRun.rc`) and the key of its inputs (`WhitelistRun.key`): the version and the prefix of Lean, the bytes of the
file it runs, and for each folder of its LEAN_PATH (the command's, named `cmd`, then the tree's `path`, each named as
written) every file under it, sorted by path, its path and its bytes, but the files Lean does not read that check.sh
writes beside its runs (`.out`, `.scan`, `.key`, `.rc`). With `--reuse EARLIER` (and so with keys), EARLIER being the
WORK folder of an earlier run made with keys, a tree whose key is the key of the tree of that name there takes that
run's output and exit code, and Lean is not run for it: Lean writes the same output for the same inputs. Everything
after Lean's run (the reading of its rows, the targets, the record, the ledger) runs on every run, so a change of the
manifest's laws or modules, of the ledger, of the targets or of the record is read as without reuse; a change of the
command or of a module a tree reads is a change of that tree's key.

With a store (KERNEL_LEAN_STORE, and KERNEL_LEAN_WORK the folder ROOT, as check.sh sets them; ../leanmemo.py), the
command and the cases are built through the store, and a tree that `--reuse` does not take has its rows kept in the
store module by module (run_stored below): a tree whose every module has its rows there runs no Lean, and otherwise Lean
gives the rows of the modules that have none (`#whitelist ... only`), put together with the others in the order the
command prints them.

It prints one line per tree and per folder of modules, the fence, the failures not in the ledger and the lines of the
ledger met by none, and ends with `WHITELIST ALL GOOD` (exit 0) or `WHITELIST FAILED` (exit 1). Python's standard library alone;
Lean 4.35.0 on the path or in ~/.lean/lean-4.35.0-linux/bin.
"""
import glob, hashlib, os, shutil, subprocess, sys, tomllib
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(HERE))
import leanmemo   # noqa: E402  (../leanmemo.py: the store of the runs of Lean, and the records of the modules)
DRIVER = leanmemo.sha(os.path.abspath(__file__))   # this file, which writes what the command reads and reads its rows
LEANMEMO = os.path.join(os.path.dirname(HERE), 'leanmemo.py')
VERDICTS = ('CHAIN', 'TARGET', 'RULE', 'FORMULA', 'WORD', 'FAIL', 'SEMANTIC')
MARKS = ('collapse', 'nested', 'derived-premise', 'letter-premise', 'fourth-letter', 'letter-context', 'letter-names',
         'eleven')


def lean():
    p = os.path.expanduser('~/.lean/lean-4.35.0-linux/bin/lean')
    return p if os.path.exists(p) else (shutil.which('lean') or 'lean')


def die(msg):
    print(f'FAIL whitelist: {msg}')
    print('WHITELIST FAILED')
    sys.exit(1)


def modules(root, globs, exclude):
    """the modules a list of globs names: each .olean file it matches, as its folder (relative to ROOT) and its module
    name relative to that folder of the LEAN_PATH (the file's stem: the trees here are flat)"""
    out = []
    for g in globs:
        hits = sorted(p for p in glob.glob(os.path.join(root, g)) if p.endswith('.olean') and p not in exclude)
        if not hits:
            die(f'the glob {g} matches no .olean file under {root}')
        out += [(os.path.relpath(os.path.dirname(p), root), os.path.basename(p)[:-len('.olean')]) for p in hits]
    return out


def read_ledger(path):
    led = defaultdict(set)
    if not path:
        return led
    with open(path, encoding='utf-8') as fh:
        for i, line in enumerate(fh, 1):
            line = line.rstrip('\n')
            if not line or line.startswith('#'):
                continue
            parts = line.split('\t')
            if len(parts) != 3:
                die(f'{path}:{i}: not three fields separated by tabs')
            if parts[2] in led[(parts[0], parts[1])]:
                die(f'{path}:{i}: the line is written twice')
            led[(parts[0], parts[1])].add(parts[2])
    return led


def read_targets(path):
    """the targets: (folder/module, declaration) -> statement, in the order written"""
    out = {}
    if not path:
        return out
    with open(path, encoding='utf-8') as fh:
        for i, line in enumerate(fh, 1):
            line = line.rstrip('\n')
            if not line or line.startswith('#'):
                continue
            parts = line.split('\t')
            if len(parts) != 3:
                die(f'{path}:{i}: not three fields separated by tabs')
            if (parts[0], parts[1]) in out:
                die(f'{path}:{i}: the target {parts[0]} {parts[1]} is written twice')
            out[(parts[0], parts[1])] = parts[2]
    return out


def claims(decls, imports, inside):
    """the three claims of the article's appendix on the formalization, read on the compiled modules. decls: (module,
    name, verdict as the command gives it, categories); imports: module -> the modules its file imports, as Lean's
    header of the module holds them; inside: the modules read. Returns, for each claim, the cases where it fails:
    (1) the constants that are no CHAIN, RULE, TARGET, WORD or FORMULA, so possibly a theorem that ends in no tie;
    (2) the constants that are, or name at any depth, an inductive type, a constructor or a recursor;
    (3) the modules that import a module not read, which is Lean's library"""
    one = sorted((m, n) for m, n, v, c in decls if v not in ('CHAIN', 'RULE', 'TARGET', 'WORD', 'FORMULA'))
    two = sorted((m, n) for m, n, v, c in decls if 'induction' in c.split(','))
    three = sorted((m, i) for m, im in imports.items() for i in im if i not in inside)
    return one, two, three


def read_cases(path):
    """the cases: name -> (verdict, marks, law), in the order written"""
    out = {}
    with open(path, encoding='utf-8') as fh:
        for i, line in enumerate(fh, 1):
            line = line.rstrip('\n')
            if not line or line.startswith('#'):
                continue
            parts = line.split('\t')
            if len(parts) != 4 or parts[1] not in VERDICTS or parts[3] not in ('law', '-'):
                die(f'{path}:{i}: not a name, a verdict, the marks and `law` or `-`, separated by tabs')
            if parts[0] in out:
                die(f'{path}:{i}: the case {parts[0]} is written twice')
            out[parts[0]] = (parts[1], parts[2], parts[3] == 'law')
    return out


def read_from(dirs, m):
    """the folder from which Lean reads the module m, its path being the folders `dirs` ((name, path) pairs, in order): the
    first that holds the root of its name, as a file or as a folder. None when none does: a module of Lean's own library"""
    top = m.split('.')[0]
    return next((n for n, d in dirs if os.path.isfile(os.path.join(d, top + '.olean')) or
                 os.path.isdir(os.path.join(d, top))), None)


def misplaced(files, dirs):
    """the modules, of the (folder, module) pairs `files`, that Lean does not read from their folder, its path being
    `dirs`: (folder, module, the folder from which Lean reads one of that name)"""
    return [(p, m, read_from(dirs, m)) for p, m in files if read_from(dirs, m) != p]


def fence(files, imports, gated, where):
    """the imports that cross the fence in a tree, from its gated modules `files` on, at every depth. imports: (folder,
    module) -> the modules that file imports; gated: the (folder, module) pairs gated in some tree and semantic in none;
    where: a module's name -> the folder from which Lean reads it in this tree, None for Lean's own library. A file is
    named by its folder and its module, since two trees may have a module of one name, and what a module imports is read
    here, on this tree's path, whatever another tree reads under that name. A gated module may import a gated module and
    Lean's library alone. Returns (the importing file, the imported one)"""
    out, seen, todo = [], set(files), sorted(files, reverse=True)
    while todo:
        f = todo.pop()
        for g in ((where(i), i) for i in imports[f] if where(i) is not None):
            if g not in gated:
                out.append((f, g))
            elif g not in seen:
                seen.add(g); todo.append(g)
    return out


def lean_lines(text):
    """the rows of Lean's message, one a line; the first may follow the message's place (`FILE:L:C: info: `)"""
    return [l.split(' info: ', 1)[1] if ' info: ' in l and not l.startswith(('DECL', 'ROOT')) else l
            for l in text.split('\n')]


OPTIONS = 'set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n'   # before the command, in every run of it

SKIP = ('.out', '.scan', '.key', '.rc')   # what check.sh writes beside its runs of Lean, which Lean does not read


def tree_key(lean_id, src, folders):
    """the key of a run of Lean on the file src with the LEAN_PATH of folders ((name, path) pairs, in order): the sha256
    of Lean's version and prefix, the sha256 of src, and per folder its name, then every file under it (links followed)
    that is not a directory and does not end in SKIP, sorted by its path relative to the folder, its sha256 and that
    path; None when a file cannot be read"""
    h = hashlib.sha256()
    h.update(lean_id.encode() + b'\0')
    try:
        with open(src, 'rb') as fh:
            h.update(hashlib.sha256(fh.read()).digest())
        for name, d in folders:
            h.update(b'folder\0' + name.encode() + b'\0')
            fs = sorted(os.path.relpath(os.path.join(a, f), d) for a, _, ns in os.walk(d, followlinks=True) for f in ns
                        if not f.endswith(SKIP))
            for f in fs:
                with open(os.path.join(d, f), 'rb') as fh:
                    h.update(hashlib.sha256(fh.read()).digest() + f.encode() + b'\0')
    except OSError:
        return None
    return h.hexdigest()


def held(earlier, key):
    """the output and the exit code kept for a tree in an earlier work folder when its key there is key, or None"""
    try:
        with open(os.path.join(earlier, 'WhitelistRun.key'), encoding='utf-8') as fh:
            if fh.read().strip() != key:
                return None
        with open(os.path.join(earlier, 'WhitelistRun.out'), encoding='utf-8', newline='') as fh:
            out = fh.read()
        with open(os.path.join(earlier, 'WhitelistRun.rc'), encoding='utf-8') as fh:
            return out, int(fh.read().strip())
    except (OSError, ValueError):
        return None


def lean_stored(out, srcdir, stem, olean, lp):
    """a run of Lean through ../leanmemo.py (kept in the store and taken from it, when the environment names one): its
    exit code and its messages"""
    r = subprocess.run([sys.executable, '-I', '-B', LEANMEMO, out, srcdir, stem] + ([olean] if olean else []),
                       env={**os.environ, 'LEAN_PATH': lp})
    with open(out, encoding='utf-8', newline='') as fh:
        return r.returncode, fh.read()


def put(path, text):
    """a file of the store, written whole and put in place by one rename"""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = f'{path}.tmp-{os.getpid()}'
    with open(tmp, 'w', encoding='utf-8', newline='') as fh:
        fh.write(text)
    os.replace(tmp, path)


def got(path):
    try:
        with open(path, encoding='utf-8', newline='') as fh:
            text = fh.read()
        os.utime(path)
        return text
    except OSError:
        return None


def run_stored(L, store, root, cmd, t, d, mods, folder, lp, lines_of):
    """The rows of a tree by modules, each module's rows kept in the store (STORE/whitelist/AB/KEY, ../leanmemo.py)
    under the key of what they depend on, or None when the tree has no such keys. The rows of a module are those the
    command prints for its constants: each verdict is given from the constants it names alone, and whether a failing
    constant it names is named by `VIA` or by its root causes depends on which modules are read here. So the key of a
    module's rows is the sha256 of: this file (DRIVER), the key of the command's build (its
    record), the laws and the key of each law's module, the module's folder and name and its key (its record: the key of
    its build, which covers the bytes of every module it reads at every depth), and the modules read here among those it
    reads, itself included. The key of the tree's rows is the sha256 of this file, the key of the command's build, the
    tree's path, its laws and each module with its key. A tree whose key is in the store takes its rows from there and
    runs no Lean; otherwise Lean runs once with `only` and no module, for the order of the modules and the laws'
    modules, and once more with `only` and the modules whose rows are not in the store, if any. The rows are put
    together in the order of the modules, as the command without `only` prints them. Every module the tree reads, at
    every depth, must have a record that its files and the LEAN_PATH meet (leanmemo.Reader), or the tree has no key."""
    try:
        ident, prefix = leanmemo.lean_id(L)
        rd = leanmemo.Reader(root, lp, os.path.join(prefix, 'lib', 'lean'))
        ckey, _ = rd.module(rd.rel(os.path.join(cmd, 'Whitelist.olean')))
        keys = {}
        for m in mods:
            k, deps = rd.module(os.path.join(folder[(t['name'], m)], m + '.olean'))
            for q, kq in deps.items():
                rd.module(q, kq)
            keys[m] = (k, deps)
    except (leanmemo.NoKey, OSError, ValueError):
        return None
    WL = os.path.join(store, 'whitelist')
    laws = t.get('laws', [])
    h = hashlib.sha256(('whitelist tree 1\0' + DRIVER + '\0' + ckey + '\0' + '\0'.join(t['path']) + '\0'
                        + ' '.join(laws) + '\0'
                        + ''.join(f'{folder[(t["name"], m)]}/{m}\0{keys[m][0]}\0' for m in mods)).encode()).hexdigest()
    text = got(os.path.join(WL, h[:2], h))
    if text is not None:
        return text.split('\n') if text else []
    head = 'import Whitelist\n' + ''.join(f'import {m}\n' for m in mods) + OPTIONS + '#whitelist ' + ' '.join(mods) \
        + ' | ' + ' '.join(laws) + ' only'
    def lean_only(name, shown):
        src = os.path.join(d, name + '.lean')
        with open(src, 'w', encoding='utf-8') as fh:
            fh.write(head + ''.join(' ' + m for m in shown) + '\n')
        r = subprocess.run([L, src], env={**os.environ, 'LEAN_PATH': ':'.join(lp)}, capture_output=True, text=True,
                           cwd=d)
        out = r.stdout + r.stderr
        with open(os.path.join(d, name + '.out'), 'w', encoding='utf-8', newline='') as fh:
            fh.write(out)
        ls = lines_of(out)
        if r.returncode != 0 or sum(1 for l in ls if l.startswith('SUMMARY\t')) != 1:
            return None
        rows, order, lawmods = defaultdict(list), None, {}
        for l in ls:
            f = l.split('\t')
            if f[0] == 'SUMMARY':
                break   # the last line, the modules read printed on as many lines as Lean takes
            if f[0] in ('IMPORT', 'DECL', 'ROOT', 'VIA') and len(f) > 2:
                rows[f[1]].append(l)
            elif f[0] == 'ORDER' and len(f) == 2 and order is None:
                order = f[1].split(' ') if f[1] else []
            elif f[0] == 'LAW' and len(f) == 3:
                lawmods[f[1]] = f[2]
            elif l.strip():
                return None   # a line the command does not print: no rows are kept
        if order is None or sorted(order) != sorted(mods) or set(rows) - set(shown) or set(lawmods) != set(laws):
            return None
        return rows, order, lawmods
    info = lean_only('WhitelistInfo', [])
    if info is None:
        return None
    _, order, lawmods = info
    try:
        lawkeys = []
        for l in laws:
            m = lawmods[l]
            p = next((os.path.join(e, m + '.olean') for e in lp if os.path.isfile(os.path.join(e, m + '.olean'))), None)
            if p is None:
                return None
            lawkeys.append(f'{l}\0{rd.rel(p)}\0{rd.module(rd.rel(p))[0]}')
    except (leanmemo.NoKey, OSError, ValueError):
        return None
    names = set(mods)
    def mkey(m):
        k, deps = keys[m]
        near = sorted({m} | {os.path.basename(q)[:-len('.olean')] for q in deps} & names)
        return hashlib.sha256(('whitelist module 1\0' + DRIVER + '\0' + ckey + '\0' + '\0'.join(lawkeys) + '\0'
                               + f'{folder[(t["name"], m)]}/{m}\0{k}\0' + ' '.join(near)).encode()).hexdigest()
    mk = {m: mkey(m) for m in mods}
    blocks = {}
    for m in mods:
        b = got(os.path.join(WL, mk[m][:2], mk[m]))
        if b is not None:
            blocks[m] = b.split('\n') if b else []
    miss = [m for m in mods if m not in blocks]
    if miss:
        res = lean_only('WhitelistBatch', miss)
        if res is None or res[1] != order or res[2] != lawmods:
            return None
        for m in miss:
            blocks[m] = res[0].get(m, [])
            put(os.path.join(WL, mk[m][:2], mk[m]), '\n'.join(blocks[m]))
    rows = [l for m in order for l in blocks[m]]
    put(os.path.join(WL, h[:2], h), '\n'.join(rows))
    return rows


def main(argv):
    args = argv[1:]
    ledger = wledger = targets_path = None
    if '--targets' in args:
        i = args.index('--targets'); targets_path = args[i + 1]; del args[i:i + 2]
    collapse_path = wcollapse = None
    keys = '--keys' in args
    if keys:
        args.remove('--keys')
    reuse = None
    if '--reuse' in args:
        i = args.index('--reuse'); reuse = os.path.abspath(args[i + 1]); del args[i:i + 2]; keys = True
    if '--collapse' in args:
        i = args.index('--collapse'); collapse_path = args[i + 1]; del args[i:i + 2]
    if '--write-collapse' in args:
        i = args.index('--write-collapse'); wcollapse = args[i + 1]; del args[i:i + 2]
    if '--ledger' in args:
        i = args.index('--ledger'); ledger = args[i + 1]; del args[i:i + 2]
    if '--write-ledger' in args:
        i = args.index('--write-ledger'); wledger = args[i + 1]; del args[i:i + 2]
    if len(args) != 3:
        print(__doc__); sys.exit(2)
    manifest, root, work = (os.path.abspath(a) for a in args)
    with open(manifest, 'rb') as fh:
        man = tomllib.load(fh)
    trees = man.get('tree', [])
    if not trees:
        die(f'{manifest} names no tree')
    # the cover: every folder of the sources that holds a Lean file is built on a tree's path or named as not built,
    # and every module built on a tree's path is read by a tree or excluded, so no module escapes the check
    cover = man.get('cover')
    if cover:
        src = os.path.normpath(os.path.join(os.path.dirname(manifest), cover['source']))
        paths = {p.split('/')[0] for t in trees for p in t['path']}
        unbuilt = set(cover.get('unbuilt', []))
        for d in sorted(os.listdir(src)):
            q = os.path.join(src, d)
            if os.path.isdir(q) and not d.startswith('.') and any(
                    f.endswith('.lean') for _, _, fs in os.walk(q) for f in fs):
                if d not in paths and d not in unbuilt:
                    die(f'the folder {d}/ of the sources holds Lean files and is neither on a tree\'s path nor named '
                        f'as not built')
    read_by_globs = {p for t in trees for k in ('gated', 'semantic', 'exclude') for g in t.get(k, [])
                     for p in glob.glob(os.path.join(root, g))}
    for t in trees:
        for p in t['path']:
            for o in sorted(glob.glob(os.path.join(root, p, '*.olean'))):
                if o not in read_by_globs:
                    die(f'{os.path.relpath(o, root)} is built on the path of the tree {t["name"]} and read by no tree')
    # the folders external to the kernel: no module of one is gated
    external = man.get('fence', {}).get('external', [])
    for t in trees:
        for g in t.get('gated', []):
            if g.split('/')[0] in external:
                die(f'the tree {t["name"]} reads {g} as gated, and {g.split("/")[0]}/ is external to the kernel')
    os.makedirs(work, exist_ok=True)
    L = lean()
    # the store (../leanmemo.py), when the environment names one and the modules were built in ROOT as its work folder
    store = os.environ.get('KERNEL_LEAN_STORE') or None
    if store and os.path.normpath(os.path.abspath(os.environ.get('KERNEL_LEAN_WORK', ''))) != root:
        store = None
    store = os.path.abspath(store) if store else None
    if reuse and os.path.realpath(reuse) == os.path.realpath(work):
        reuse = None   # its trees' folders are emptied below before they could be read
    lean_id = None
    if keys:
        v = subprocess.run([L, '--version'], capture_output=True, text=True)
        pf = subprocess.run([L, '--print-prefix'], capture_output=True, text=True)
        lean_id = (v.stdout + v.stderr).strip() + ' ' + (pf.stdout + pf.stderr).strip()
    # the command, built with no folder of the modules on Lean's path
    cmd = os.path.join(work, 'cmd')
    shutil.rmtree(cmd, ignore_errors=True); os.makedirs(cmd)
    rc, out = lean_stored(os.path.join(cmd, 'Whitelist.out'), HERE, 'Whitelist', os.path.join(cmd, 'Whitelist.olean'), cmd)
    if rc != 0 or out.strip():
        die(f'the command does not build: {out.strip()[:400]}')
    # the whitelist's own cases (Cases.lean, cases.tsv): every verdict and every mark as written
    cases = read_cases(os.path.join(HERE, 'cases.tsv'))
    for m in ('Cases', 'CasesNext'):
        rc, out = lean_stored(os.path.join(cmd, m + '.out'), HERE, m, os.path.join(cmd, m + '.olean'), cmd)
        if rc != 0 or out.strip():
            die(f'the cases do not build: {out.strip()[:400]}')
    with open(os.path.join(cmd, 'CasesRun.lean'), 'w', encoding='utf-8') as fh:
        fh.write('import Whitelist\nimport Cases\nimport CasesNext\n#whitelist Cases CasesNext | '
                 + ' '.join(n for n, (_, _, law) in cases.items() if law) + '\n')
    rc, out = lean_stored(os.path.join(cmd, 'CasesRun.out'), cmd, 'CasesRun', None, cmd)
    seen = {f[2]: (f[3], f[5]) for f in (l.split('\t') for l in lean_lines(out)) if f[0] == 'DECL' and len(f) == 8}
    if rc != 0 or not seen:
        die(f'Lean on the cases exits {rc}: {out.strip()[:600]}')
    case_bad = [f'FAIL whitelist case {n}: {seen[n][0]} {seen[n][1]}, the cases say {v} {m}'
                for n, (v, m, _) in cases.items() if n in seen and seen[n] != (v, m)]
    case_bad += [f'FAIL whitelist case {n}: not read' for n in cases if n not in seen]
    case_bad += [f'FAIL whitelist case {n}: read, and not written in the cases' for n in seen if n not in cases]
    # the fence, tried on the two files of the cases: CasesNext imports Cases, which it may only where Cases is gated
    imports = {('cmd', f[1]): f[2].split() for f in (l.split('\t') for l in lean_lines(out))
               if f[0] == 'IMPORT' and len(f) == 3}
    two = [('cmd', 'Cases'), ('cmd', 'CasesNext')]
    tried = [fence(g, imports, g, lambda i: read_from([('cmd', cmd)], i)) if set(imports) == set(two) else None
             for g in ({*two}, {two[1]})]
    if tried != [[], [(two[1], two[0])]]:
        case_bad.append(f'FAIL whitelist case fence: {tried}, where CasesNext may import Cases only when it is gated')
    # and on four files: a/M imports N, b/N imports X, and X is the gated b/X on the path `b`, sem/X on the path `sem, b`
    four = {('a', 'M'): ['N'], ('b', 'N'): ['X'], ('b', 'X'): [], ('sem', 'X'): []}
    tried = [fence([('a', 'M')], four, set(four) - {('sem', 'X')}, {'N': 'b', 'X': x}.get) for x in ('b', 'sem')]
    if tried != [[], [(('b', 'N'), ('sem', 'X'))]]:
        case_bad.append(f'FAIL whitelist case fence at the second step: {tried}, where N may import X only from b/')
    # and a module with the name of one of the command's, in a folder behind the command's: Lean reads the command's
    named = os.path.join(work, 'cases')
    shutil.rmtree(named, ignore_errors=True); os.makedirs(named)
    for m in ('CasesNext', 'Other'):
        shutil.copyfile(os.path.join(cmd, 'CasesNext.olean'), os.path.join(named, m + '.olean'))
    tried = misplaced([('cases', 'CasesNext'), ('cases', 'Other')], [('cmd', cmd), ('cases', named)])
    if tried != [('cases', 'CasesNext', 'cmd')]:
        case_bad.append(f'FAIL whitelist case name: {tried}, where CasesNext alone is read from the folder of the command')
    # the claims, tried on CasesClaims: each finds its case, and (2) not the case of (1)
    rc, out = lean_stored(os.path.join(cmd, 'CasesClaims.out'), HERE, 'CasesClaims',
                          os.path.join(cmd, 'CasesClaims.olean'), cmd)
    if rc != 0 or out.strip():
        die(f'the cases of the claims do not build: {out.strip()[:400]}')
    with open(os.path.join(cmd, 'ClaimsRun.lean'), 'w', encoding='utf-8') as fh:
        fh.write('import Whitelist\nimport CasesClaims\n#whitelist CasesClaims\n')
    rc, out = lean_stored(os.path.join(cmd, 'ClaimsRun.out'), cmd, 'ClaimsRun', None, cmd)
    cl = [l.split('\t') for l in lean_lines(out)]
    got = claims([(f[1], f[2], f[3], f[4]) for f in cl if f[0] == 'DECL' and len(f) == 8],
                 {f[1]: f[2].split() for f in cl if f[0] == 'IMPORT' and len(f) == 3}, {'CasesClaims'})
    if rc != 0 or not got[0]:
        case_bad.append(f'FAIL whitelist case claim (1): {got[0][:4]}, where it must find WhitelistClaims.notTie')
    elif ('CasesClaims', 'WhitelistClaims.notTie') not in got[0]:
        case_bad.append(f'FAIL whitelist case claim (1): {got[0][:4]}, where it must find WhitelistClaims.notTie')
    for n in ('WhitelistClaims.byRec', 'WhitelistClaims.Word'):
        if ('CasesClaims', n) not in got[1]:
            case_bad.append(f'FAIL whitelist case claim (2): {got[1][:4]}, where it must find {n}')
    if ('CasesClaims', 'WhitelistClaims.notTie') in got[1]:
        case_bad.append('FAIL whitelist case claim (2): it finds WhitelistClaims.notTie, which names no inductive type')
    if not any(m == 'CasesClaims' and i.split('.')[0] == 'Init' for m, i in got[2]):
        case_bad.append(f'FAIL whitelist case claim (3): {got[2][:4]}, where it must find that CasesClaims imports Init')
    print(f'whitelist cases: {len(cases)} written, {len(cases) - len(case_bad)} as written')
    for l in case_bad:
        print(l)
    if case_bad:
        print('WHITELIST FAILED'); sys.exit(1)
    rows, roots, vias, semantic_mods, gated_mods, folder = [], defaultdict(list), defaultdict(list), set(), set(), {}
    claim_decls = []   # (folder/module, name, the command's verdict, categories): semantic modules too
    imported, reads = {}, {}   # (folder, module) -> the modules that file imports; tree -> the folders of Lean's path there
    for t in trees:
        name = t['name']
        exclude = {p for g in t.get('exclude', []) for p in glob.glob(os.path.join(root, g))}
        gated_f = modules(root, t.get('gated', []), exclude)
        sem_f = modules(root, t.get('semantic', []), exclude)
        folder.update({(name, m): f for f, m in gated_f + sem_f})
        gated, sem = [m for _, m in gated_f], [m for _, m in sem_f]
        mods = gated + sem
        dup = [m for m, n in Counter(mods).items() if n > 1]
        if dup:
            die(f'the tree {name} names the modules {dup} twice')
        semantic_mods |= {(name, m) for m in sem}
        gated_mods |= {(name, m) for m in gated}
        d = os.path.join(work, name)
        shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
        src = os.path.join(d, 'WhitelistRun.lean')
        with open(src, 'w', encoding='utf-8') as fh:
            fh.write('import Whitelist\n' + ''.join(f'import {m}\n' for m in mods))
            fh.write(OPTIONS + '#whitelist ' + ' '.join(mods)
                     + (' | ' + ' '.join(t['laws']) if t.get('laws') else '') + '\n')
        reads[name] = [("the command's folder", cmd)] + [(p, os.path.join(root, p)) for p in t['path']]
        for p, m, q in misplaced(gated_f + sem_f, reads[name]):
            die(f'the tree {name} names {p}/{m}, and Lean reads {m} there from {q}')
        lp = ':'.join(p for _, p in reads[name])
        key = tree_key(lean_id, src, [('cmd', cmd)] + [(p, os.path.join(root, p)) for p in t['path']]) if keys else None
        got_ = held(os.path.join(reuse, name), key) if reuse and key else None
        stored = None
        if not got_ and store:
            stored = run_stored(L, store, root, cmd, t, d, mods, folder, lp.split(':'), lean_lines)
        if got_:
            out, rc = got_
        elif stored is not None:
            c = Counter(l.split('\t')[3] for l in stored if l.startswith('DECL\t'))
            out = '\n'.join(stored + ['SUMMARY\t' + ' '.join(mods) + '\t' + ', '.join(
                f'{k} {c[k]}' for k in ('CHAIN', 'RULE', 'FORMULA', 'WORD', 'FAIL'))]) + '\n'
            rc = 0
        else:
            r = subprocess.run([L, src], env={**os.environ, 'LEAN_PATH': lp}, capture_output=True, text=True, cwd=d)
            out, rc = r.stdout + r.stderr, r.returncode
        with open(os.path.join(d, 'WhitelistRun.out'), 'w', encoding='utf-8', newline='') as fh:
            fh.write(out)
        if key:
            with open(os.path.join(d, 'WhitelistRun.rc'), 'w', encoding='utf-8') as fh:
                fh.write(f'{rc}\n')
            with open(os.path.join(d, 'WhitelistRun.key'), 'w', encoding='utf-8') as fh:
                fh.write(key + '\n')
        lines = lean_lines(out)
        summ = [l for l in lines if l.startswith('SUMMARY\t')]
        if rc != 0 or len(summ) != 1:
            die(f'Lean on the tree {name} exits {rc} with no one summary: {out.strip()[:600]}')
        imports = {}
        for l in lines:
            f = l.split('\t')
            if f[0] == 'IMPORT':
                if len(f) != 3 or f[1] in imports:
                    die(f'a row of the imports of the tree {name} cannot be read: {l[:200]}')
                imports[f[1]] = f[2].split()
            elif f[0] == 'DECL':
                if len(f) != 8 or f[3] not in VERDICTS:
                    die(f'a row of the tree {name} cannot be read: {l[:200]}')
                claim_decls.append((f'{folder.get((name, f[1]), "?")}/{f[1]}', f[2], f[3], f[4]))
                if (name, f[1]) in semantic_mods:
                    f[3] = 'SEMANTIC'
                rows.append([name, folder.get((name, f[1]), '?')] + f[1:])
            elif f[0] == 'ROOT':
                if len(f) != 4:
                    die(f'a root of the tree {name} cannot be read: {l[:200]}')
                roots[(name, f[1], f[2])].append(f[3])
            elif f[0] == 'VIA':
                if len(f) != 5:
                    die(f'a row of the tree {name} cannot be read: {l[:200]}')
                vias[(name, f[1], f[2])].append((f[3], f[4]))
        if set(imports) != set(mods):
            die(f'the tree {name}: no row of the imports of {sorted(set(mods) - set(imports))[:4]}')
        imported.update({(folder[(name, m)], m): v for m, v in imports.items()})
    # the fence: what each gated module imports is gated in some tree and semantic in none, or of Lean's library
    semantic_f = {(folder[k], k[1]) for k in semantic_mods}
    gated_f = {(folder[k], k[1]) for k in gated_mods} - semantic_f
    crossed = {(t['name'], f, g) for t in trees for f, g in fence(
        [(folder[k], k[1]) for k in gated_mods if k[0] == t['name']], imported, gated_f,
        lambda i: read_from(reads[t['name']], i))}
    fence_bad = [f'FAIL whitelist fence: {f[0]}/{f[1]} ({n}) is gated and imports {g[0]}/{g[1]}, '
                 f'which {"is semantic" if g in semantic_f else "is gated in no tree"}' for n, f, g in sorted(crossed)]
    # the targets: the declaration of a target proves it (TARGET) when it is a rule of a gated module, marked collapse
    # and neither nested, letter-premise, fourth-letter, letter-context nor letter-names, and its statement is the
    # target's
    targets = read_targets(targets_path)
    gated_rows = {(f'{r_[1]}/{r_[2]}', r_[3]): r_ for r_ in rows if (r_[0], r_[2]) in gated_mods}
    target_bad, n_open = [], 0
    for (m, n), want in targets.items():
        r_ = gated_rows.get((m, n))
        if r_ is None:
            n_open += 1
            continue
        marks = r_[6].split(',')
        why = ('its verdict is ' + r_[4] if r_[4] != 'RULE' else
               'it is no collapse rule' if 'collapse' not in marks else
               'a premise beyond the lines is no tie (nested)' if 'nested' in marks else
               'a premise beyond the lines ties two letters (letter-premise)' if 'letter-premise' in marks else
               'its exchanges are at more than three letters (fourth-letter)'
               if 'fourth-letter' in marks else
               'a premise beyond the lines ties two letters in a context, given its other premises (letter-context)'
               if 'letter-context' in marks else
               'its letters are not bound as F, B and T, at which a target reads the exchanges it leaves out'
               ' (letter-names)' if 'letter-names' in marks else
               f'its statement is {r_[8]}, the target says {want}' if r_[8] != want else None)
        if why:
            target_bad.append(f'FAIL whitelist target {m} {n}: {why}')
        else:
            r_[4] = 'TARGET'
    # the record of the collapse rules, printed in collapse form (those that may prove a target among them): each, its
    # module and its printed statement
    rec = sorted(f'{r_[1]}/{r_[2]}\t{r_[3]}\t{r_[8]}' for r_ in rows
                 if (r_[0], r_[2]) in gated_mods and r_[4] in ('RULE', 'TARGET') and r_[8] != '-'
                 and 'collapse' in r_[6].split(',') and not {'nested', 'letter-premise'} & set(r_[6].split(',')))
    if len(set(rec)) != len(rec):
        die('two collapse rules of one module have one name')
    if wcollapse:
        with open(wcollapse, 'w', encoding='utf-8') as fh:
            fh.write('# The collapse rules printed in collapse form, those that may prove a target among them (whitelist.py,\n'
                     '# Whitelist.lean): folder/module, the declaration, and its statement as the whitelist prints it. Written\n'
                     '# by whitelist.py --write-collapse; every rule of a gated module marked collapse and neither nested nor\n'
                     '# letter-premise, and no other.\n')
            fh.write(''.join(l + '\n' for l in rec))
        print(f'whitelist collapse record written: {len(rec)} lines')
        collapse_path = collapse_path or wcollapse
    collapse_bad = []
    if collapse_path:
        with open(collapse_path, encoding='utf-8') as fh:
            have = [l.rstrip('\n') for l in fh if l.strip() and not l.startswith('#')]
        if len(set(have)) != len(have):
            collapse_bad.append(f'FAIL whitelist collapse record: a line is written twice in {collapse_path}')
        hs, rs = set(have), set(rec)
        collapse_bad += [f'FAIL whitelist collapse record: no line for {l}' for l in sorted(rs - hs)]
        collapse_bad += [f'FAIL whitelist collapse record: {l}: no such collapse rule' for l in sorted(hs - rs)]
        print(f'whitelist collapse record: {len(rec)} rules, {len(have)} lines, '
              f'{len(rs - hs)} missing, {len(hs - rs)} met by no rule')
        for l in collapse_bad[:40]:
            print(l)
    with open(os.path.join(work, 'report.tsv'), 'w', encoding='utf-8') as fh:
        fh.write('# tree\tfolder\tmodule\tname\tverdict\tcategories\tmarks\treasons\tstatement\n')
        for r_ in rows:
            fh.write('\t'.join(r_) + '\n')
    # the counts by tree, and the failures by category
    by = defaultdict(Counter)
    for r_ in rows:
        k = (r_[0], r_[1])
        by[k][r_[4]] += 1
        for x in r_[6].split(','):
            if x != '-':
                by[k][x] += 1
        if r_[4] == 'RULE' and 'nested' in r_[6].split(','):
            by[k]['rule:nested'] += 1
        if r_[4] == 'FAIL':
            for c in r_[5].split(','):
                by[k]['fail:' + c] += 1
    for k in sorted(by, key=lambda k: ([t['name'] for t in trees].index(k[0]), k[1])):
        c = by[k]
        cats = ', '.join(f'{x[5:]} {v}' for x, v in sorted(c.items()) if x.startswith('fail:'))
        counted = (f'; counted: results {c["CHAIN"] + c["TARGET"]}, derived rules {c["RULE"] - c["rule:nested"]}'
                   if c['CHAIN'] + c['TARGET'] + c['RULE'] else '')
        print(f"whitelist {k[1]}/ ({k[0]}): " + ', '.join(f'{v} {c[v]}' for v in VERDICTS if c[v])
              + ''.join(f', {x} {c[x]}' for x in MARKS if c[x]) + counted
              + (f' (failures by category: {cats})' if cats else ''))
    print(f'whitelist fence: {len(gated_mods)} gated modules, {len(crossed)} imports that cross it; external: '
          f'{", ".join(f"{x}/" for x in external) or "none named"}')
    for l in fence_bad[:40]:
        print(l)
    # the claims, on every module read, gated or semantic
    inside = {m for _, m in folder}   # the modules read, by name, in every tree
    by_mod = {f'{f}/{m}': im for (f, m), im in imported.items()}
    c1, c2, c3 = claims(claim_decls, by_mod, inside)
    claim_bad = ([f'FAIL whitelist claim (1): {m} {n}: no tie in Horn form, no named word or formula' for m, n in c1[:20]]
                 + [f'FAIL whitelist claim (2): {m} {n}: an inductive type, a constructor or a recursor, or names one'
                    for m, n in c2[:20]]
                 + [f'FAIL whitelist claim (3): {m} imports {i}, which no tree reads (Lean\'s library, or a module excluded)'
                    for m, i in c3[:20]])
    print(f'whitelist claims: (1) {len(claim_decls) - len(c1)} of {len(claim_decls)} constants a theorem ending in a '
          f'tie, a named word or a named formula; (2) {len(c2)} that are or name an inductive type, a constructor or a '
          f'recursor; (3) {len(by_mod)} modules, {len({m for m, _ in c3})} importing Lean\'s library')
    for l in claim_bad:
        print(l)
    print(f'whitelist targets: {len(targets)} written, {len(targets) - n_open - len(target_bad)} proved, {n_open} open')
    for l in target_bad:
        print(l)
    # The ledger. A module is named by its folder and its name (prelude/Q6 and ternary/Q6 are two). The causes of a
    # failure: its own reasons; the causes of each failing constant it names from outside the modules read; and each
    # semantic constant it names. A failing constant of a gated module that it names is no cause here: that constant
    # is read on its own row. A module every constant of which fails is listed once, by `*`, with its causes and the
    # number of its failures (`count: N`); any other failure is listed by its name, `fails` and its causes.
    fails = [r_ for r_ in rows if r_[4] == 'FAIL']   # tree, folder, module, name, verdict, categories, ...
    mkey = lambda r_: f'{r_[1]}/{r_[2]}'
    def causes(r_):
        out = list(dict.fromkeys(roots[(r_[0], r_[2], r_[3])]))
        for dm, d in vias[(r_[0], r_[2], r_[3])]:
            if (r_[0], dm) in semantic_mods:
                out.append(f'names the semantic constant {d}')
        return out
    nmod = Counter(mkey(r_) for r_ in rows)
    nfail = Counter(mkey(r_) for r_ in fails)
    gkeys = {f'{folder[k]}/{k[1]}' for k in gated_mods}
    grown = []
    if wledger:
        # with --ledger too, a line of the ledger written that is not in the given one (but a count) is new
        old = {(m, n, c) for (m, n), cs in read_ledger(ledger).items() for c in cs} if ledger else None
        out = []
        for m in sorted(nfail):
            if m not in gkeys:
                continue
            rs = [r_ for r_ in fails if mkey(r_) == m]
            if nfail[m] == nmod[m]:
                out.append(f'{m}\t*\tcount: {nfail[m]}')
                out += [f'{m}\t*\t{c}' for c in sorted({c for r_ in rs for c in causes(r_)})]
            else:
                for r_ in sorted(rs, key=lambda r_: r_[3]):
                    out += [f'{m}\t{r_[3]}\t{c}' for c in ['fails'] + sorted(set(causes(r_)))]
        with open(wledger, 'w', encoding='utf-8') as fh:
            fh.write('# The failures of the whitelist in the gated modules (whitelist.py, Whitelist.lean): folder/module,\n'
                     '# a declaration or * (every constant of the module, with their number), and a cause. Written by\n'
                     '# whitelist.py --write-ledger.\n')
            fh.write(''.join(l + '\n' for l in out))
        print(f'whitelist ledger written: {len(out)} lines, {len(fails)} failures')
        if old is not None:
            # a line not in the old ledger is new; a count is new when its module had none, or when it is larger
            oldcount = {m: int(c[len('count: '):]) for m, n, c in old if n == '*' and c.startswith('count: ')}
            def grows(l):
                m, n, c = l.split('\t')
                if c.startswith('count: '):
                    return m not in oldcount or int(c[len('count: '):]) > oldcount[m]
                return (m, n, c) not in old
            grown = [l for l in out if grows(l)]
            print(f'whitelist ledger: {len(old)} lines before, {len(grown)} new')
            for l in grown[:40]:
                print(f'FAIL whitelist ledger grows: {l}')
        ledger = wledger
    led = read_ledger(ledger)
    bad, used = 0, set()
    for m in sorted(nfail):
        if m in gkeys and (m, '*') in led:
            want = [c for c in led[(m, '*')] if c.startswith('count: ')]
            if want != [f'count: {nfail[m]}'] or nfail[m] != nmod[m]:
                bad += 1
                print(f'FAIL whitelist {m}: {nfail[m]} of its {nmod[m]} constants fail; the ledger says {want or "nothing"} for *')
            used |= {(m, '*', c) for c in want}
    for r_ in fails:
        mod, name = mkey(r_), r_[3]
        if mod not in gkeys:
            continue
        star = (mod, '*') in led
        allowed = led.get((mod, name), set()) | led.get((mod, '*'), set())
        need = causes(r_) + ([] if star else ['fails'])
        miss = [c for c in need if c not in allowed]
        for c in need:
            if c in led.get((mod, name), set()):
                used.add((mod, name, c))
            elif c in led.get((mod, '*'), set()):
                used.add((mod, '*', c))
        if miss:
            bad += 1
            if bad <= 40:
                print(f'FAIL whitelist {mod} {name}: {r_[5]}: {miss[0]}' + (f' (and {len(miss) - 1} more)' if len(miss) > 1 else ''))
    if bad > 40:
        print(f'FAIL whitelist: {bad - 40} more failures not in the ledger')
    bad += len(target_bad) + len(case_bad) + len(grown) + len(collapse_bad) + len(fence_bad) + len(c1) + len(c2) + len(c3)
    stale = sorted((m, n, c) for (m, n), cs in led.items() for c in cs if (m, n, c) not in used)
    for m, n, c in stale[:40]:
        print(f'FAIL whitelist ledger: {m}\t{n}\t{c}: no failure rests on it now; strike the line')
    if len(stale) > 40:
        print(f'FAIL whitelist ledger: {len(stale) - 40} more lines met by no failure')
    if bad or stale:
        print('WHITELIST FAILED'); sys.exit(1)
    print(f'whitelist {len(rows)} constants read: every failure of a gated module is in the ledger '
          f'({sum(1 for r_ in fails if mkey(r_) in gkeys)} constants), every line of the ledger is met')
    print('WHITELIST ALL GOOD')


if __name__ == '__main__':
    main(sys.argv)
