"""prune.py <gen> <src> <to>: a copy of <gen> without what nothing reaches.

Everything in <src> (code by hand) is kept, and so is what it names, and what that names, and so on. Names are
compared without their paths, so the result errs on the side of keeping. `<to>/dropped.tsv` lists the rest."""
import collections, glob, os, re, shutil, sys

gen, src, to = sys.argv[1:4]
CLEAN = re.compile(r'//[^\n]*|"(?:[^"\\\n$]|\\.|\$(?!\{))*"')
TOKEN = re.compile(r'(\.?)\b([A-Za-z_]\w*)\b(\s*[(<:]|)')
PATH = re.compile(r'([\w.]+)$')
HOLE = re.compile(r'\$\{([^}]*)\}')
START = re.compile(r'^(?=@|(?:pub )?(?:fn|impl|const|struct|enum|trait)\b)', re.M)
HEAD = re.compile(r'(?:@[^\n]*\n)*(?:pub )?(fn|impl|const|struct|enum|trait)\b\s*(.*)')


def words(text):
    """What a piece of code may refer to: types and constants by any mention, functions by a call or a path."""
    out = set()
    for m in TOKEN.finditer(CLEAN.sub(' ', text)):
        dot, w, after = m.groups()
        after = after.strip()
        if w[0].islower() or w[0] == '_':
            if after == ':': continue
            if dot and not after and not is_path(m): continue
        out.add(w)
    for h in HOLE.findall(text): out |= {w for w in re.findall(r'[A-Za-z_]\w*', h)}
    return out


def is_path(m):
    """`Type.name` or `crate.module.name`, not a field of a value."""
    p = PATH.search(m.string[max(0, m.start() - 60):m.start()])
    if not p: return False
    s = p.group(1).split('.')
    return s[-1][:1].isupper() or s[0] in roots_ns


files = [f for f in glob.glob(gen + '/**/*.blood', recursive=True) if not os.path.relpath(f, gen).startswith(('_dyn', '_rs'))]
roots_ns = {re.sub('-', '_', os.path.relpath(f, gen).split('/')[0]) for f in files}
items, by, need, order = {}, collections.defaultdict(list), {}, collections.defaultdict(list)
for f in files:
    s = open(f).read()
    parts = START.split(s)
    # Attributes belong to the item after them.
    joined, i = [parts[0]], 1
    while i < len(parts):
        p = parts[i]
        while p.startswith('@') and '\n' in p and i + 1 < len(parts) and not HEAD.match(p): i += 1; p += parts[i]
        joined.append(p); i += 1
    for n, p in enumerate(joined):
        k = (f, n)
        order[f].append(k)
        m = HEAD.match(p)
        # A comment above an item was split off with the item before it, and stays there.
        items[k] = p
        if not m: need[k] = set(); by[None].append(k); continue
        kind, rest = m.groups()
        if kind == 'fn':
            path = re.match(r'[\w.]+', rest).group(0).split('.')
            need[k] = {path[-1]} | ({path[-2]} if len(path) > 1 else set())
        elif kind == 'impl':
            h = re.sub(r'<[^{]*?>(?=\s|$)', ' ', rest)
            tr, _, ty = rest.partition(' for ')
            last = lambda x: re.findall(r'[\w.]+', re.sub(r'<.*', '', x))[-1:] or ['']
            t, y = last(tr.split('> ')[-1] if tr.startswith('<') else tr)[0].split('.')[-1], last(ty)[0].split('.')[-1]
            need[k] = {y}
        else: need[k] = {re.match(r'\w+', rest).group(0)}
        for w in need[k]: by[w].append(k)

decl = {n for k in items for n in need[k]}
live_words, live, todo = set(), set(), []


def reach(ws):
    # `FooDyn` is made from the trait `Foo`.
    ws = ws | {w[:-3] for w in ws if w.endswith('Dyn')}
    for w in ws - live_words:
        live_words.add(w)
        for k in by.get(w, ()):
            if k not in live and need[k] <= live_words | (need[k] - decl): live.add(k); todo.append(k)


for k in by[None]: live.add(k); todo.append(k)
arenas = {}
for f in glob.glob(gen + '/*/arenas.tsv'):
    for l in open(f):
        c = l.rstrip('\n').split('\t')
        if len(c) > 1: arenas[c[0]] = c[1]
start = {'main', 'Globals', 'new', 'default', 'hole', 'show', 'str', 'Opaque', 'default_'}
for f in glob.glob(src + '/**/*.blood', recursive=True) + glob.glob(gen + '/_rs/rs.blood'): start |= words(open(f).read())
for h in glob.glob(gen + '/*/*.tsv'): pass
rows = [l.rstrip('\n').split('\t') for f in glob.glob(gen + '/*/dyn.tsv') for l in open(f)]
reach(start)
while todo or True:
    while todo:
        k = todo.pop()
        # Reading a value back out of its shared slot names the slot only.
        reach(words(items[k]))
    more = set()
    for w in list(live_words):
        if w in arenas: more |= words(arenas[w])
        # `T.hole()` and the rest of what the translator writes for a type goes with the type.
    for r in rows:
        if r[0] == 'sig': more |= words(' '.join(r[3:4])) if r[1].split('.')[-1] in live_words else set()
    if more <= live_words: break
    reach(more)

os.makedirs(to, exist_ok=True)
for d in os.listdir(gen):
    p = os.path.join(gen, d)
    if os.path.isdir(p) and d != '_dyn': shutil.copytree(p, os.path.join(to, d), dirs_exist_ok=True)
gone = collections.Counter(); kept = collections.Counter()
with open(to + '/dropped.tsv', 'w') as log:
    for f, ks in order.items():
        r = os.path.relpath(f, gen); out = []
        ns = re.search(r'^namespace (\S+)', items[ks[0]], re.M)
        for k in ks:
            c = r.split('/')[0]; isfn = bool(re.match(r'(?:pub )?fn ', items[k]))
            if k in live: out.append(items[k]); kept[c] += isfn
            else:
                gone[c] += isfn
                log.write(f"{r}\t{HEAD.match(items[k]).group(1)}\t{(ns.group(1) if ns else '')}.{'.'.join(sorted(need[k]))}\n")
        open(os.path.join(to, r), 'w').write(''.join(out))
for d in os.listdir(to):
    p = f'{to}/{d}/dyn.tsv'
    if os.path.exists(p):
        ls = [l for l in open(p) if not (l.startswith('use\t') and l.rstrip('\n').split('\t')[1].split('.')[-1] + 'Dyn' not in live_words)]
        ls = [l for l in ls if not l.startswith('impl\t') or (lambda c: c[2] in live_words or c[3].split('<')[0].split('.')[-1] in live_words or c[3].split('<')[0].split('.')[-1] not in decl)(l.rstrip('\n').split('\t'))]
        open(p, 'w').writelines(ls)
    p = f'{to}/{d}/arenas.tsv'
    if os.path.exists(p): ls = [l for l in open(p) if l.split('\t')[0] in live_words]; open(p, 'w').writelines(ls)
print(' '.join(f'{c}:{kept[c]}/{kept[c] + gone[c]}' for c in sorted(kept | gone)))
