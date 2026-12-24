"""prune.py <gen> <src> <to>: a copy of <gen> without what nothing reaches.

Uses rustc's resolved call graph (`<gen>/*/calls.tsv`) when present so method names do not leak across unrelated
types, falling back to word matching for crates without `calls.tsv`. Everything in `<src>` and `<gen>/_hand` is kept
as roots, along with everything they reach. `<to>/dropped.tsv` lists the rest."""
import collections, glob, os, re, shutil, sys

gen, src, to = sys.argv[1:4]
only = set(sys.argv[4:]) if len(sys.argv) > 4 else None
only_src = {c.replace('-', '_') for c in only} if only else None
CLEAN = re.compile(r'//[^\n]*|"(?:[^"\\\n$]|\\.|\$(?!\{))*"')
TOKEN = re.compile(r'(\.?)\b([A-Za-z_]\w*)\b(\s*[(<:]|)')
QUAL = re.compile(r'\b([A-Z]\w*)\.([a-z_]\w*)\b')
FULL_PATH = re.compile(r'\b([a-z_]\w*(?:\.[A-Za-z_]\w*)+)\b')
PATH = re.compile(r'([\w.]+)$')
HOLE = re.compile(r'\$\{([^}]*)\}')
START = re.compile(r'^(?=@|(?:pub )?(?:fn|impl|const|struct|enum|trait)\b)', re.M)
HEAD = re.compile(r'(?:@[^\n]*\n)*(?:pub )?(fn|impl|const|struct|enum|trait)\b\s*(.*)')

# Methods synthesized or implicitly called for a live type (not always present as explicit Rust calls).
TYPE_HELPERS = {
    'hole', 'default_', 'default', 'show', 'to_text', 'fmt_debug', 'fmt_display',
    'clone', 'eq', 'ne', 'cmp', 'partial_cmp', 'hash', 'drop', 'discr', 'from_discr',
    'all', 'from_bits_truncate', 'from_bits', 'bits', 'empty', 'contains',
}


MARK = re.compile(r'_IO_\w*')


def clean(text):
    # What a call asks of a template (`f_IO_..`) names no function of its own.
    return MARK.sub('', CLEAN.sub(' ', text))


def words(text):
    """What a piece of code may refer to: types and constants by any mention, functions by a call or a path."""
    out = set()
    c = clean(text)
    for m in TOKEN.finditer(c):
        dot, w, after = m.groups()
        after = after.strip()
        if w[0].islower() or w[0] == '_':
            if after == ':': continue
            if dot and not after and not is_path(m): continue
        out.add(w)
    for h in HOLE.findall(text): out |= {w for w in re.findall(r'[A-Za-z_]\w*', h)}
    return out


def type_words(text):
    """Type, constant, arena, and generated-thunk tokens in a Blood item."""
    out = set()
    c = clean(text)
    for m in TOKEN.finditer(c):
        dot, w, after = m.groups()
        after = after.strip()
        if w[0].isupper() or w.startswith(('rc_', 'f_', 'F')):
            out.add(w)
        elif after == '(' and not dot:
            out.add(w)
    for h in HOLE.findall(text):
        for w in re.findall(r'[A-Za-z_]\w*', h):
            if w[0].isupper() or w.startswith(('rc_', 'f_')): out.add(w)
    return out


def is_path(m):
    """`Type.name` or `crate.module.name`, not a field of a value."""
    p = PATH.search(m.string[max(0, m.start() - 60):m.start()])
    if not p: return False
    s = p.group(1).split('.')
    return s[-1][:1].isupper() or s[0] in roots_ns


def strip_half(name):
    for sfx in ('_take', '_put', '_h'):
        if name.endswith(sfx): return name[:-len(sfx)]
    return name


files = [
    f for f in glob.glob(gen + '/**/*.blood', recursive=True)
    if not os.path.relpath(f, gen).startswith(('_dyn', '_rs', '_hand'))
    and (only is None or os.path.relpath(f, gen).split('/')[0] in only)
]
roots_ns = {re.sub('-', '_', os.path.relpath(f, gen).split('/')[0]) for f in files}
has_graph = {
    os.path.basename(os.path.dirname(f))
    for f in glob.glob(gen + '/*/calls.tsv')
    if only is None or os.path.basename(os.path.dirname(f)) in only
}

items, order = {}, collections.defaultdict(list)
by_word = collections.defaultdict(list)      # fallback word-based index
by_fq = collections.defaultdict(list)        # exact qualified id -> [k]
by_type_short = collections.defaultdict(list) # short Type name -> [type fq]
by_type_method = collections.defaultdict(list) # (TypeShort, method) -> [k]
by_free_fn = collections.defaultdict(list)   # free fn short name -> [k]
by_const = collections.defaultdict(list)     # const short name -> [k]
by_mono = collections.defaultdict(list)      # generated unique fn name -> [k]
type_items = collections.defaultdict(list)   # type:fq or TypeShort -> [k] (struct/enum/trait/impl/helpers)
item_meta = {}                               # k -> (crate, kind, fq, base_fq, need_words)

for f in files:
    crate = os.path.relpath(f, gen).split('/')[0]
    s = open(f).read()
    ns_m = re.search(r'^namespace (\S+)', s, re.M)
    ns = ns_m.group(1) if ns_m else ''
    parts = START.split(s)
    # Attributes belong to the item after them.
    joined, i = [parts[0]], 1
    while i < len(parts):
        p = parts[i]
        while p.startswith('@') and '\n' in p and i + 1 < len(parts) and not HEAD.match(p):
            i += 1; p += parts[i]
        joined.append(p); i += 1
    for n, p in enumerate(joined):
        k = (f, n)
        order[f].append(k)
        items[k] = p
        m = HEAD.match(p)
        if not m:
            item_meta[k] = (crate, 'hdr', '', '', set())
            by_word[None].append(k)
            continue
        kind, rest = m.groups()
        if kind == 'fn':
            path = re.match(r'[\w.]+', rest).group(0).split('.')
            fq = f'{ns}.{".".join(path)}' if ns else '.'.join(path)
            base_fq = f'{ns}.{".".join(path[:-1] + [strip_half(path[-1])])}' if ns else '.'.join(path[:-1] + [strip_half(path[-1])])
            need = {path[-1]} | ({path[-2]} if len(path) > 1 else set())
            item_meta[k] = (crate, 'fn', fq, base_fq, need)
            by_fq[fq].append(k)
            if base_fq != fq: by_fq[base_fq].append(k)
            if len(path) >= 2:
                by_type_method[(path[-2], path[-1])].append(k)
                b = strip_half(path[-1])
                if b != path[-1]: by_type_method[(path[-2], b)].append(k)
                if path[-1] in TYPE_HELPERS or b in TYPE_HELPERS:
                    type_items[f'type:{ns}.{path[-2]}'].append(k)
                    type_items[path[-2]].append(k)
            else:
                by_free_fn[path[-1]].append(k)
                if path[-1].startswith('f_') and len(path[-1]) > 6:
                    by_mono[path[-1]].append(k)
            if crate not in has_graph:
                for w in need: by_word[w].append(k)
        elif kind == 'impl':
            tr, _, ty = rest.partition(' for ')
            last = lambda x: re.findall(r'[\w.]+', re.sub(r'<.*', '', x))[-1:] or ['']
            y = last(ty)[0].split('.')[-1]
            need = {y}
            item_meta[k] = (crate, 'impl', '', '', need)
            type_items[y].append(k)
            by_word[y].append(k)
        elif kind == 'const':
            nm = re.match(r'\w+', rest).group(0)
            fq = f'{ns}.{nm}' if ns else nm
            need = {nm}
            item_meta[k] = (crate, 'const', fq, fq, need)
            by_fq[fq].append(k)
            by_const[nm].append(k)
            by_word[nm].append(k)
        else:
            nm = re.match(r'\w+', rest).group(0)
            fq = f'{ns}.{nm}' if ns else nm
            need = {nm}
            item_meta[k] = (crate, kind, fq, fq, need)
            by_fq[f'type:{fq}'].append(k)
            by_fq[fq].append(k)
            by_type_short[nm].append(f'type:{fq}')
            type_items[f'type:{fq}'].append(k)
            type_items[nm].append(k)
            by_word[nm].append(k)

# Methods a trait cannot hold carry the trait's name: `Type.method_the_trait`.
snake = lambda n: re.sub(r'(?<=[^_])(?=[A-Z])', '_', n).lower()
suffixes = {'_' + snake(m) for k, p in items.items() if item_meta[k][1] == 'trait' for m in [re.match(r'\w+', HEAD.match(p).group(2)).group(0)]}
methods_of = collections.defaultdict(set)    # TypeShort -> such methods
types_with = collections.defaultdict(set)    # method -> {TypeShort}
bare = {}                                    # method -> its name in Rust
for t, m in by_type_method:
    parts = m.split('_')
    for i in range(1, len(parts)):
        if '_' + '_'.join(parts[i:]) in suffixes or '_' + strip_half('_'.join(parts[i:])) in suffixes:
            bare[m] = '_'.join(parts[:i]); methods_of[t].add(m); types_with[m].add(t); break
live_methods = set()
CALL = re.compile(r'\.([a-z_]\w*)\s*[<(]')


def mark_method(m):
    if m in live_methods or m not in bare: return
    live_methods.add(m)
    for t in types_with[m]:
        if t in live_types:
            for k in by_type_method[(t, m)]: mark_item(k)


# Load rustc call graphs from `calls.tsv`.
edges = collections.defaultdict(set)         # FROM -> {TO}
impls_by_trait = collections.defaultdict(list) # trait:M -> [(type:T, IMPL_FN)]
impls_by_type = collections.defaultdict(list)  # type:T -> [(trait:M, IMPL_FN)]
for cf in glob.glob(gen + '/*/calls.tsv'):
    if only is not None and os.path.basename(os.path.dirname(cf)) not in only: continue
    with open(cf) as fh:
        for l in fh:
            c = l.rstrip('\n').split('\t')
            if len(c) == 3 and c[0] == 'call':
                edges[c[1]].add(c[2])
            elif len(c) == 4 and c[0] == 'impl':
                impls_by_trait[c[1]].append((c[2], c[3]))
                impls_by_type[c[2]].append((c[1], c[3]))

# Load arenas and dyn tables.
arenas = {}
for af in glob.glob(gen + '/*/arenas.tsv'):
    if only is not None and os.path.basename(os.path.dirname(af)) not in only: continue
    for l in open(af):
        c = l.rstrip('\n').split('\t')
        if len(c) > 1: arenas[c[0]] = c[1]

dyn_rows = [
    l.rstrip('\n').split('\t')
    for df in glob.glob(gen + '/*/dyn.tsv')
    if only is None or os.path.basename(os.path.dirname(df)) in only
    for l in open(df)
]
dyn_sigs = collections.defaultdict(list)  # trait_q -> [(target, head)]
dyn_impls = collections.defaultdict(list) # trait_q -> [type_abs]
dyn_fns = collections.defaultdict(list)   # fn_short (e.g. FBool4b18) -> [(ns, sig)]
dyn_traits = {}                           # short_name -> trait_q
for r in dyn_rows:
    if r[0] == 'trait' and len(r) >= 4:
        dyn_traits[r[3]] = r[1]
    elif r[0].startswith('sig') and len(r) >= 4:
        target = r[2].split(':', 1)[-1]
        dyn_sigs[r[1]].append((target, r[3]))
    elif r[0] == 'impl' and len(r) >= 4:
        dyn_impls[r[1]].append(r[3].split('<')[0])
    elif r[0] == 'fn' and len(r) >= 4:
        dyn_fns[r[1].split('.')[-1]].append((r[2], r[3]))

decl = {n for k in items for n in item_meta[k][4]}
live = set()
live_nodes = set()    # qualified nodes (fq, type:fq, trait:fq)
live_types = set()    # short Type names
live_words = set()    # all live words (used for fallback crates & dyn/arenas filtering)
live_traits = set()   # trait:fq
live_dyn = set()      # trait_q whose <Trait>Dyn is live
todo_items = []
todo_nodes = []


def mark_item(k):
    if k in live: return
    live.add(k)
    todo_items.append(k)
    _, kind, fq, base_fq, _ = item_meta[k]
    if fq:
        mark_node(fq)
        if base_fq != fq: mark_node(base_fq)
        head, _, last = fq.rpartition('.')
        if last in bare: mark_node(f'{head}.{bare[last]}')
        if kind in ('struct', 'enum', 'trait'):
            mark_node(f'type:{fq}')
            mark_type_short(fq.rsplit('.', 1)[-1])


def mark_node(node):
    if not node or node in live_nodes: return
    live_nodes.add(node)
    todo_nodes.append(node)
    if node.startswith('type:'):
        short = node[5:].rsplit('.', 1)[-1]
        if short: mark_type_short(short)
        for k in type_items.get(node, ()): mark_item(k)
        for tr, imp in impls_by_type.get(node, ()):
            if tr in live_traits: mark_node(imp)
    elif node.startswith('trait:'):
        live_traits.add(node)
        # Also mark the trait type itself live.
        tr_ty = node[6:].rsplit('.', 1)[0]
        mark_node(f'type:{tr_ty}')
        for ty, imp in impls_by_trait.get(node, ()):
            if ty == 'type:' or ty in live_nodes: mark_node(imp)
    for k in by_fq.get(node, ()): mark_item(k)
    # Also activate sibling halves (_take/_put/_h).
    b = strip_half(node)
    if b != node:
        for k in by_fq.get(b, ()): mark_item(k)


def mark_type_short(name):
    if not name: return
    if name.endswith('Dyn'):
        base = name[:-3]
        if base in dyn_traits: mark_dyn(dyn_traits[base])
        mark_type_short(base)
    if name in live_types: return
    live_types.add(name)
    live_words.add(name)
    for fq in by_type_short.get(name, ()): mark_node(fq)
    for k in type_items.get(name, ()): mark_item(k)
    for m in methods_of.get(name, ()):
        if m in live_methods:
            for k in by_type_method[(name, m)]: mark_item(k)
    # Any method explicitly called from hand-written `src/` on a now-live type.
    for m in src_methods:
        for k in by_type_method.get((name, m), ()): mark_item(k)
    # Fallback crates: trigger word reachability.
    for k in by_word.get(name, ()):
        if k not in live and item_meta[k][0] not in has_graph:
            need = item_meta[k][4]
            if need <= live_words | (need - decl): mark_item(k)


def mark_dyn(trait_q):
    if trait_q in live_dyn: return
    live_dyn.add(trait_q)
    short = trait_q.rsplit('.', 1)[-1]
    live_words.add(short)
    live_words.add(short + 'Dyn')
    mark_node(f'type:{trait_q}')
    for target, head in dyn_sigs.get(trait_q, ()):
        for w in type_words(head):
            mark_word_token(w)
        # Keep trait method on every concrete impl of this dyn trait.
        for ty_abs in dyn_impls.get(trait_q, ()):
            mark_node(f'type:{ty_abs}')
            mark_node(f'{ty_abs}.{target}')
            b = strip_half(target)
            if b != target: mark_node(f'{ty_abs}.{b}')
            ty_short = ty_abs.rsplit('.', 1)[-1]
            for k in by_type_method.get((ty_short, target), ()): mark_item(k)
            if b != target:
                for k in by_type_method.get((ty_short, b), ()): mark_item(k)
    for ty_abs in dyn_impls.get(trait_q, ()):
        mark_node(f'type:{ty_abs}')


def mark_word_token(w):
    if not w: return
    is_new = w not in live_words
    live_words.add(w)
    if w in arenas:
        for aw in type_words(arenas[w]): mark_word_token(aw)
    if w in dyn_fns and is_new:
        fn_enum = 'Fn' + w
        mark_type_short(fn_enum)
        for fns_ns, fns_sig in dyn_fns[w]:
            if fns_ns:
                mark_node(f'type:{fns_ns}.{fn_enum}')
                mark_node(f'{fns_ns}.{fn_enum}.call')
            for sw in type_words(fns_sig): mark_word_token(sw)
    if w.endswith('Dyn'):
        base = w[:-3]
        if base in dyn_traits: mark_dyn(dyn_traits[base])
        mark_type_short(base)
    if w in by_type_short or w in type_items:
        mark_type_short(w)
    if w in by_const:
        for k in by_const[w]: mark_item(k)
    if w in by_mono:
        for k in by_mono[w]: mark_item(k)
    if is_new:
        for k in by_word.get(w, ()):
            if k not in live and item_meta[k][0] not in has_graph:
                need = item_meta[k][4]
                if need <= live_words | (need - decl): mark_item(k)


# Always keep file headers.
for k in by_word[None]: mark_item(k)

# Collect roots from hand-written `src/`, `_hand/`, and `_rs/rs.blood`.
src_files = (
    [f for f in glob.glob(src + '/**/*.blood', recursive=True) if only_src is None or os.path.relpath(f, src).split('/')[0] in only_src]
    + [f for f in glob.glob(gen + '/_hand/**/*.blood', recursive=True) if only is None or os.path.relpath(f, gen + '/_hand').split('/')[0] in only]
    + glob.glob(gen + '/_rs/rs.blood')
)
src_text = '\n'.join(open(f).read() for f in src_files)
src_clean = clean(src_text)
src_words = words(src_text) | type_words(src_text) | {'main', 'Globals', 'Opaque'}
# Methods invoked in hand-written code (e.g. `.foo(` or `Type.foo`).
src_methods = set(re.findall(r'\.([a-z_]\w*)\s*[<(]', src_clean))
src_methods |= {m for _, m in QUAL.findall(src_clean)}
src_methods |= {'new', 'default', 'default_', 'hole', 'show', 'to_text'}

# Seed hand-written roots.
for p in FULL_PATH.findall(src_clean):
    mark_node(p)
    mark_node(f'type:{p}')
for ty, m in QUAL.findall(src_clean):
    mark_type_short(ty)
    for k in by_type_method.get((ty, m), ()): mark_item(k)
for w in src_words:
    mark_word_token(w)
    # Free functions named directly in hand-written code.
    if w in by_free_fn:
        for k in by_free_fn[w]: mark_item(k)
    # Any `main` entry point in generated crates.
    if w == 'main':
        for k in by_free_fn.get('main', ()): mark_item(k)

# Fixed-point propagation across both rustc's `calls.tsv` graph and Blood-level type/helper mentions.
while todo_items or todo_nodes:
    while todo_nodes:
        node = todo_nodes.pop()
        for nxt in edges.get(node, ()):
            mark_node(nxt)
    while todo_items:
        k = todo_items.pop()
        crate, kind, fq, base_fq, _ = item_meta[k]
        txt = items[k]
        if crate not in has_graph:
            for w in words(txt): mark_word_token(w)
            continue
        c = clean(txt)
        for m in CALL.findall(c): mark_method(m)
        # Types, constants, arenas, generated thunks, and same-module bare calls in this item's Blood code.
        ns_m = re.search(r'^namespace (\S+)', items[order[k[0]][0]], re.M)
        cur_ns = ns_m.group(1) if ns_m else ''
        for w in type_words(txt):
            mark_word_token(w)
            if cur_ns and f'{cur_ns}.{w}' in by_fq:
                mark_node(f'{cur_ns}.{w}')
        # Explicit `Type.method` calls synthesized by the translator (e.g. `Foo.default_()`, `Foo.hole()`).
        for ty, m in QUAL.findall(c):
            mark_type_short(ty)
            for mk in by_type_method.get((ty, m), ()): mark_item(mk)
        # Explicit qualified paths (e.g. `ns.sub.func` or `ns.sub.Type.method`).
        for p in FULL_PATH.findall(c):
            if p in by_fq: mark_node(p)
            if f'type:{p}' in by_fq: mark_node(f'type:{p}')

os.makedirs(to, exist_ok=True)
for d in os.listdir(gen):
    p = os.path.join(gen, d)
    if os.path.isdir(p) and d != '_dyn':
        shutil.copytree(p, os.path.join(to, d), dirs_exist_ok=True)

gone = collections.Counter(); kept = collections.Counter()
with open(to + '/dropped.tsv', 'w') as log:
    for f, ks in order.items():
        r = os.path.relpath(f, gen); out = []
        ns = re.search(r'^namespace (\S+)', items[ks[0]], re.M)
        for k in ks:
            c = r.split('/')[0]; isfn = bool(re.match(r'(?:@[^\n]*\n)*(?:pub )?fn ', items[k]))
            if k in live: out.append(items[k]); kept[c] += isfn
            else:
                gone[c] += isfn
                log.write(f"{r}\t{HEAD.match(items[k]).group(1)}\t{(ns.group(1) if ns else '')}.{'.'.join(sorted(item_meta[k][4]))}\n")
        open(os.path.join(to, r), 'w').write(''.join(out))

for d in os.listdir(to):
    p = f'{to}/{d}/dyn.tsv'
    if os.path.exists(p):
        ls = [l for l in open(p) if not (l.startswith('use\t') and l.rstrip('\n').split('\t')[1] not in live_dyn and l.rstrip('\n').split('\t')[1].split('.')[-1] + 'Dyn' not in live_words)]
        ls = [l for l in ls if not l.startswith('impl\t') or (lambda c: c[2] in live_words or c[3].split('<')[0].split('.')[-1] in live_words or c[3].split('<')[0].split('.')[-1] not in decl)(l.rstrip('\n').split('\t'))]
        ls = [l for l in ls if not l.startswith('fn\t') or (lambda c: c[1].split('.')[-1] in live_words and (not c[2] or f'type:{c[2]}.Fn{c[1].split(".")[-1]}' in live_nodes))(l.rstrip('\n').split('\t'))]
        open(p, 'w').writelines(ls)
    p = f'{to}/{d}/arenas.tsv'
    if os.path.exists(p):
        ls = [l for l in open(p) if l.split('\t')[0] in live_words]
        open(p, 'w').writelines(ls)

print(' '.join(f'{c}:{kept[c]}/{kept[c] + gone[c]}' for c in sorted(kept | gone)))
