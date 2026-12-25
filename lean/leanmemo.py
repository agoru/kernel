"""One run of Lean on one source file, kept in a store by the key of its inputs and taken from there when the same
inputs come again: every run of Lean of the Lean folder's checks goes through it.

    python3 -I leanmemo.py OUT SRCDIR STEM [OLEAN]
    python3 -I leanmemo.py --prune STORE SECONDS

The first form runs `lean [-o OLEAN] STEM.lean` in the folder SRCDIR (OLEAN read there, as Lean reads it) with the
LEAN_PATH of the environment, writes Lean's messages (its output and its errors, as one stream) to OUT and exits with
Lean's exit code, as the shell line `(cd SRCDIR && lean [-o OLEAN] STEM.lean) > OUT 2>&1` would. With OLEAN, every file
an earlier run wrote beside it (the files named by OLEAN's path without `.olean` and an extension, but those the checks
write beside a run of Lean, which end in `.out`, `.scan`, `.key` or `.rc`, and a source, `.lean`) and the module's
record (below) are removed first.

With KERNEL_LEAN_STORE set to a folder (the store) and KERNEL_LEAN_WORK to the work folder, a run has a key when every
folder of its LEAN_PATH, OLEAN and every module it reads lie in the work folder, each named by its path relative to it.
The key is the sha256 of: this file; the version and the prefix of Lean (`lean --version`, `lean --print-prefix`); the
folders of the LEAN_PATH, in order; the name of the source and OLEAN; the sha256 of the source; and for each module Lean
reads for the imports of the source (`lean --deps`, Lean's own resolution of them on that LEAN_PATH, in its order)
outside Lean's own library, its path and its key. The key of a module is the key of the run that wrote it, kept in its
record, the file `NAME.build.key` beside its `.olean`, written here once Lean has written the module or it was taken
from the store: the key, the sha256 of each file of the module, and the modules that run read at every depth, each with
its key. So a key covers the bytes of the source and of every module Lean reads for it, at every depth: Lean reads no
other input, and it writes the same bytes and messages for the same inputs (Lean 4.35.0, whose output does not depend on
the folder it runs in). A run has no key when Lean cannot read the imports, when a module it reads has no record, when a
file of a module it reads at any depth is not the file its record names (its bytes, or where Lean finds it: the first
folder of the LEAN_PATH that holds the first component of its name, as Lean looks a module up, not in Lean's own
library), or when two records name one module with two keys.

A run with a key whose entry is in the store takes that entry: its messages, its exit code and the files Lean wrote,
each checked against the sha256 the entry holds, and Lean is not run (an entry that fails that check is not taken).
A run with a key that Lean ends with exit code 0 or 1 (a run that is killed is not kept), and whose messages do not
name the work folder or the store, is kept in the store, in an entry written whole and then put in place by one
rename, so two runs at once keep one entry. A run with no key, or with neither variable set, runs Lean and keeps
nothing. The record of a module is written only with a key.

The store holds a folder for each run kept (STORE/lean/AB/KEY, AB the first two characters of the key) and the
whitelist's rows (STORE/whitelist/AB/KEY, whitelist/whitelist.py). The second form removes from the store every entry
not taken or written in the last SECONDS seconds.
Python's standard library alone; Lean 4.35.0 on the path.
"""
import hashlib, os, shutil, subprocess, sys, time

SKIP = ('.out', '.scan', '.key', '.rc')   # what the checks write beside a run of Lean, which Lean does not read
OWN = SKIP + ('.lean',)                   # and a source written beside the module (a generated file): not the module's
RECORD = '.build.key'                     # the record of a module, beside its .olean (a `.key` file, read by no key)
OKRC = (0, 1)                             # the exit codes of a run of Lean that ends by itself


class NoKey(Exception):
    pass


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as fh:
        for b in iter(lambda: fh.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


SELF = sha(os.path.abspath(__file__))   # this file, which says what a key covers and how an entry is kept


def outputs(stem):
    """the files of a module, named by the path of its .olean without `.olean` (stem): that path and any extension, but
    what the checks write beside a run of Lean and a source"""
    d, n = os.path.split(stem)
    try:
        names = os.listdir(d)
    except OSError:
        return []
    return sorted(f[len(n):] for f in names if f.startswith(n + '.') and not f.endswith(OWN))


def clear(stem):
    for s in outputs(stem):
        os.remove(stem + s)
    try:
        os.remove(stem + RECORD)
    except FileNotFoundError:
        pass


def lean_id(lean, extra=None):
    """the version and the prefix of Lean as one text, and the prefix; with extra (a command of Lean and its folder),
    also that command's output, the three run at once"""
    procs = [subprocess.Popen([lean, a], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
             for a in ('--version', '--print-prefix')]
    if extra:
        argv, cwd, env = extra
        procs.append(subprocess.Popen([lean] + argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                      stderr=subprocess.DEVNULL, text=True))
    outs = [(p.communicate(), p.returncode) for p in procs]
    (vo, ve), vr = outs[0]
    (po, pe), pr = outs[1]
    if vr or pr:
        raise NoKey('lean --version or --print-prefix fails')
    ident = (vo + ve).strip() + ' ' + (po + pe).strip()
    if extra:
        (eo, _), er = outs[2]
        return ident, po.strip(), (eo if er == 0 else None)
    return ident, po.strip()


def read_record(path):
    """a record: (key, {suffix: sha256}, {module path: key})"""
    key, files, deps = None, {}, {}
    with open(path, encoding='utf-8') as fh:
        for line in fh:
            f = line.rstrip('\n').split('\t')
            if f[0] == 'key' and len(f) == 2 and key is None:
                key = f[1]
            elif f[0] == 'file' and len(f) == 3 and f[1] not in files:
                files[f[1]] = f[2]
            elif f[0] == 'dep' and len(f) == 3 and f[1] not in deps:
                deps[f[1]] = f[2]
            else:
                raise NoKey(f'{path}: a line that is no part of a record')
    if not key or not files:
        raise NoKey(f'{path}: no key or no file')
    return key, files, deps


def record_text(key, files, deps):
    return (f'key\t{key}\n' + ''.join(f'file\t{s}\t{files[s]}\n' for s in sorted(files))
            + ''.join(f'dep\t{m}\t{deps[m]}\n' for m in sorted(deps)))


class Reader:
    """the modules a run reads, each checked once against its record and against where Lean finds it"""

    def __init__(self, work, lp, lib):
        self.work, self.lp, self.lib, self.seen = work, lp, lib, {}

    def rel(self, p):
        r = os.path.relpath(os.path.normpath(p), self.work)
        if r == '.' or r.startswith('..') or os.path.isabs(r):
            raise NoKey(f'{p} is not in the work folder')
        return r

    def found(self, rel):
        """the module of that path is the one Lean finds on the LEAN_PATH by its name, not one of Lean's library"""
        d, f = os.path.split(os.path.join(self.work, rel))
        if not f.endswith('.olean') or '.' in f[:-len('.olean')]:
            raise NoKey(f'{rel}: not a module of one component')
        root = f[:-len('.olean')]
        first = next((e for e in self.lp if os.path.isdir(os.path.join(e, root))
                      or os.path.isfile(os.path.join(e, root + '.olean'))), None)
        if first is None or os.path.normpath(first) != os.path.normpath(d):
            raise NoKey(f'{rel}: Lean finds {root} elsewhere on the LEAN_PATH')
        if os.path.isdir(os.path.join(self.lib, root)) or os.path.isfile(os.path.join(self.lib, root + '.olean')):
            raise NoKey(f'{rel}: {root} is also a module of Lean\'s library')

    def module(self, rel, want=None):
        """the key of the module at that path and the modules it reads, from its record, once its files are checked"""
        if rel not in self.seen:
            stem = os.path.join(self.work, rel)[:-len('.olean')]
            try:
                key, files, deps = read_record(stem + RECORD)
            except OSError:
                raise NoKey(f'{rel}: no record')
            if outputs(stem) != sorted(files):
                raise NoKey(f'{rel}: its files are not those of its record')
            for s, h in files.items():
                if sha(stem + s) != h:
                    raise NoKey(f'{rel}: {s} is not the file of its record')
            self.found(rel)
            self.seen[rel] = (key, deps)
        key, deps = self.seen[rel]
        if want is not None and key != want:
            raise NoKey(f'{rel}: its record has another key than a module that reads it names')
        return key, deps


def compute_key(lean, work, lp, srcdir, stem, olean):
    """the key of the run and the modules it reads at every depth, with their keys"""
    ident, prefix, deps = lean_id(lean, (['--deps', stem + '.lean'], srcdir, {**os.environ, 'LEAN_PATH': ':'.join(lp)}))
    rd = Reader(work, lp, os.path.join(prefix, 'lib', 'lean'))
    for e in lp:
        rd.rel(e)
    src = os.path.join(srcdir, stem + '.lean')
    if deps is None:
        raise NoKey('lean --deps fails')
    h = hashlib.sha256()
    h.update(b'leanmemo 1\0' + SELF.encode() + b'\0' + ident.encode() + b'\0')
    for e in lp:
        h.update(b'path\0' + rd.rel(e).encode() + b'\0')
    h.update(b'source\0' + (stem + '.lean').encode() + b'\0' + (rd.rel(olean) if olean else '-').encode() + b'\0')
    h.update(bytes.fromhex(sha(src)))
    closure = {}
    lib = os.path.join(prefix, 'lib', 'lean') + os.sep
    for p in deps.split('\n'):
        if not p:
            continue
        if os.path.normpath(p).startswith(lib):
            continue
        rel = rd.rel(p)
        key, deps = rd.module(rel)
        h.update(b'import\0' + rel.encode() + b'\0' + key.encode() + b'\0')
        for m, k in list(deps.items()) + [(rel, key)]:
            if closure.setdefault(m, k) != k:
                raise NoKey(f'{m}: named with two keys')
    for m, k in closure.items():   # every module read at any depth: its record's key, its files, where Lean finds it
        rd.module(m, k)
    return h.hexdigest(), closure


def take(entry, out, olean):
    """the run kept in the store's entry, its files checked against their sha256 and copied into place: its exit code
    and its files, or None"""
    stem = olean[:-len('.olean')] if olean else None
    try:
        with open(os.path.join(entry, 'rc'), encoding='utf-8') as fh:
            rc = int(fh.read().strip())
        files = {}
        with open(os.path.join(entry, 'files'), encoding='utf-8') as fh:
            for line in fh:
                s, h = line.rstrip('\n').split('\t')
                files[s] = h
        if (files and not olean) or not os.path.isfile(os.path.join(entry, 'out')):
            return None
        for s, h in files.items():
            if sha(os.path.join(entry, 'f' + s)) != h:
                return None
        for s in files:
            shutil.copyfile(os.path.join(entry, 'f' + s), stem + s)
        shutil.copyfile(os.path.join(entry, 'out'), out)
    except (OSError, ValueError):
        if stem:
            clear(stem)
        return None
    try:
        os.utime(entry)
    except OSError:
        pass
    return rc, files


def keep(store, key, out, olean, rc):
    """the run kept as the store's entry of its key, written whole and put in place by one rename"""
    stem = olean[:-len('.olean')] if olean else None
    files = {s: sha(stem + s) for s in outputs(stem)} if stem else {}
    d = os.path.join(store, 'lean', key[:2])
    os.makedirs(d, exist_ok=True)
    tmp = os.path.join(d, f'.tmp-{key}-{os.getpid()}')
    shutil.rmtree(tmp, ignore_errors=True)
    os.makedirs(tmp)
    for s in files:
        shutil.copyfile(stem + s, os.path.join(tmp, 'f' + s))
    shutil.copyfile(out, os.path.join(tmp, 'out'))
    with open(os.path.join(tmp, 'files'), 'w', encoding='utf-8') as fh:
        fh.write(''.join(f'{s}\t{files[s]}\n' for s in sorted(files)))
    with open(os.path.join(tmp, 'rc'), 'w', encoding='utf-8') as fh:
        fh.write(f'{rc}\n')
    try:
        os.rename(tmp, os.path.join(d, key))
    except OSError:
        shutil.rmtree(tmp, ignore_errors=True)   # another run kept it first
    return files


def prune(store, seconds):
    """every entry of the store (STORE/lean/AB/KEY, a folder; STORE/whitelist/AB/KEY, a file) not taken or written in
    the last SECONDS seconds, removed"""
    cut = time.time() - seconds
    n = k = 0
    for kind in ('lean', 'whitelist'):
        top = os.path.join(store, kind)
        for a in sorted(os.listdir(top)) if os.path.isdir(top) else []:
            for e in os.listdir(os.path.join(top, a)):
                p = os.path.join(top, a, e)
                if os.path.getmtime(p) >= cut:
                    k += 1
                    continue
                if os.path.isdir(p):
                    shutil.rmtree(p, ignore_errors=True)
                else:
                    os.remove(p)
                n += 1
    print(f'leanmemo: {n} entries removed, {k} kept')


def main(argv):
    if len(argv) == 4 and argv[1] == '--prune':
        prune(argv[2], float(argv[3]))
        return 0
    if len(argv) not in (4, 5):
        print(__doc__)
        return 2
    out, srcdir, stem = argv[1:4]
    out, srcdir = os.path.abspath(out), os.path.abspath(srcdir)
    asked = argv[4] if len(argv) == 5 else None   # as Lean is given it, in SRCDIR
    olean = os.path.normpath(os.path.join(srcdir, asked)) if asked else None
    lean = shutil.which('lean') or 'lean'
    if olean:
        clear(olean[:-len('.olean')])
    store, work = os.environ.get('KERNEL_LEAN_STORE'), os.environ.get('KERNEL_LEAN_WORK')
    key = None
    if store and work:
        try:
            lp = [os.path.normpath(e) for e in os.environ.get('LEAN_PATH', '').split(':') if e]
            key, closure = compute_key(lean, os.path.normpath(os.path.abspath(work)), lp, srcdir, stem, olean)
        except (NoKey, OSError, ValueError):
            key = None
    store = os.path.abspath(store) if store else None
    if key:
        got = take(os.path.join(store, 'lean', key[:2], key), out, olean)
        if got is not None:
            rc, files = got
            if olean:
                with open(olean[:-len('.olean')] + RECORD, 'w', encoding='utf-8') as fh:
                    fh.write(record_text(key, files, closure))
            return rc
        if olean:
            clear(olean[:-len('.olean')])   # an entry that failed its check may have left files
    with open(out, 'wb') as fh:
        rc = subprocess.run([lean] + (['-o', asked] if asked else []) + [stem + '.lean'], cwd=srcdir, stdout=fh,
                            stderr=subprocess.STDOUT).returncode
    if key and rc in OKRC:
        with open(out, 'rb') as fh:
            text = fh.read()
        if all(p.encode() not in text for p in (os.path.abspath(work), store, srcdir)):
            files = keep(store, key, out, olean, rc)
        else:
            files = {s: sha(olean[:-len('.olean')] + s) for s in outputs(olean[:-len('.olean')])} if olean else {}
        if olean:
            with open(olean[:-len('.olean')] + RECORD, 'w', encoding='utf-8') as fh:
                fh.write(record_text(key, files, closure))
    return rc


if __name__ == '__main__':
    sys.exit(main(sys.argv))
