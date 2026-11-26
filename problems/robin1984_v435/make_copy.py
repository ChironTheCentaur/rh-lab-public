#!/usr/bin/env python3
"""Build the vendored source tree of problems/robin1984_v435 from the two upstream repositories at their pinned commits:
kimihiro64/Robin1984 acab1a3 (the rev nicolas_rh and robin_finite require) and the PrimeNumberTheoremAnd fork it
requires, kimihiro64/PrimeNumberTheoremAnd f8f58c74. Only the import closure of what nicolas_rh and robin_finite import
is copied (module names unchanged), with both LICENSE files.

PrimeNumberTheoremAnd modules are rebased onto upstream AlexKontorovich/PrimeNumberTheoremAnd 127b50e3 (the PNT+ that
problems/pntplus_upstream builds on Lean v4.35.0), relative to BASE = merge-base(fork, upstream):
  * fork file == upstream file, or fork file == BASE file (the fork never touched it): the upstream 127b50e3 file;
  * the fork changed it and upstream has it: `git merge-file` of fork onto upstream over BASE; on a conflict, the fork
    file (then ported by fix_v435.py like any other);
  * the fork added it (not in BASE): the fork file.
A module upstream deleted and the fork never touched is not copied (its importers' upstream versions no longer import
it). The closure is computed over the files actually chosen.

    python3 -I make_copy.py ROBIN_GIT PNT_GIT OUT      # OUT must not exist; writes OUT/Robin1984/..., OUT/pnt/PrimeNumberTheoremAnd/...

The roots are read from the import lines of nicolas_rh and robin_finite in this checkout (sorted, written to
OUT/ROOTS.txt), so the closure follows those packages, not a typed list.
"""
import io, os, re, subprocess, sys, tarfile

PINS = {'Robin1984': 'acab1a31f31e0499518a4416b63281e0b4838f9c',
        'PrimeNumberTheoremAnd': 'f8f58c749d6cde8a641348fcd5e4702993651cd6'}
UPSTREAM = '127b50e33f6033e2147921167a117af96d9ba4ea'   # PNT+ upstream, as in problems/pntplus_upstream/lakefile.toml
IMP = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][\w.']*)", re.M)
HERE = os.path.dirname(os.path.abspath(__file__))
CONSUMERS = [os.path.join(HERE, '..', p) for p in ('nicolas_rh', 'robin_finite')]


def strip(t):
    return re.sub(r'/-.*?-/', '', re.sub(r'--[^\n]*', '', t), flags=re.S)


def tree(git, rev):
    data = subprocess.run(['git', '-C', git, 'archive', rev], check=True, capture_output=True).stdout
    with tarfile.open(fileobj=io.BytesIO(data)) as t:
        return {m.name: t.extractfile(m).read() for m in t.getmembers() if m.isfile()}


def merge3(fork, base, up):
    import tempfile
    with tempfile.TemporaryDirectory() as t:
        paths = []
        for n, b in (('fork', fork), ('base', base), ('up', up)):
            paths.append(os.path.join(t, n)); open(paths[-1], 'wb').write(b)
        r = subprocess.run(['git', 'merge-file', '-p', paths[0], paths[1], paths[2]], capture_output=True)
        return r.returncode, r.stdout


def pnt_tree(git, fork_rev):
    fork, up = tree(git, fork_rev), tree(git, UPSTREAM)
    base_rev = subprocess.run(['git', '-C', git, 'merge-base', fork_rev, UPSTREAM], check=True, capture_output=True,
                              text=True).stdout.strip()
    base = tree(git, base_rev)
    out, how = {}, {}
    for p in set(fork) | set(up):
        f, u, b = fork.get(p), up.get(p), base.get(p)
        if f is None:
            out[p], how[p] = u, 'upstream-only'
        elif f == u or f == b:
            if u is not None:
                out[p], how[p] = u, 'upstream'
        elif b is None:
            out[p], how[p] = f, 'fork-added'
        elif u is None:
            out[p], how[p] = f, 'fork-modified, upstream deleted'
        else:
            rc, m = merge3(f, b, u)
            out[p], how[p] = (m, 'merged') if rc == 0 else (f, 'fork (merge conflict with upstream)')
    return out, how, base_rev


def main(robin_git, pnt_git, out):
    pnt, how, base_rev = pnt_tree(pnt_git, PINS['PrimeNumberTheoremAnd'])
    src = {'Robin1984': tree(robin_git, PINS['Robin1984']), 'PrimeNumberTheoremAnd': pnt}
    roots = set()
    for c in CONSUMERS:
        for d, _, fs in os.walk(c):
            if '/.lake' in d + '/' or '/vendor' in d + '/':
                continue
            for f in fs:
                if f.endswith('.lean'):
                    roots |= {m for m in IMP.findall(strip(open(os.path.join(d, f), encoding='utf-8').read()))
                              if m.split('.')[0] in src}
    todo, seen, files = sorted(roots), set(), {}
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        top = m.split('.')[0]
        if top not in src:
            continue
        p = m.replace('.', '/') + '.lean'
        if p not in src[top]:
            sys.exit(f'MAKE_COPY FAIL: {m} imported but {p} not in {top}@{PINS[top][:8]}')
        files[(top, p)] = src[top][p]
        todo += IMP.findall(strip(files[(top, p)].decode('utf-8')))
    os.makedirs(out)
    sub = {'Robin1984': '', 'PrimeNumberTheoremAnd': 'pnt'}   # the PNT+ copy is its own lake package, OUT/pnt
    for (top, p), b in files.items():
        os.makedirs(os.path.join(out, sub[top], os.path.dirname(p)), exist_ok=True)
        open(os.path.join(out, sub[top], p), 'wb').write(b)
    for top in src:
        open(os.path.join(out, sub[top], f'LICENSE.{top}'), 'wb').write(src[top]['LICENSE'])
    open(os.path.join(out, 'ROOTS.txt'), 'w').write(''.join(r + '\n' for r in sorted(roots)))
    open(os.path.join(out, 'PNT_SOURCES.txt'), 'w').write(f'# base {base_rev}, fork {PINS["PrimeNumberTheoremAnd"]}, upstream {UPSTREAM}\n' + ''.join(
        f'{how[p]}\t{p}\n' for t, p in sorted(files) if t == 'PrimeNumberTheoremAnd'))
    n = {t: sum(1 for k in files if k[0] == t) for t in src}
    print(f'MAKE_COPY OK: {len(roots)} roots, {n} files')


if __name__ == '__main__':
    main(*sys.argv[1:4])
