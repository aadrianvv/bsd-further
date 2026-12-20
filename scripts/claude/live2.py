#!/usr/bin/env python3
"""live2.py DUMP ROOT_CONSTANT [OUT_PREFIX] [--repo REPO] [--keep FILE] [--top N]

Reads a version-2 dump (scripts/claude/liveness/Dump.lean, plain or .zst) and closes it from ROOT_CONSTANT:
  plain   every piece of a used declaration counts as used;
  fine    an argument counts only if the parameter, structure field or local variable it feeds is used.

With --repo (a checkout of the commit the dump was made from) a declaration with no kernel reference is still
kept when the source could name it: its name occurs in code that stays and that can see it, or its source
generates further names or syntax, or it is an rfl lemma tagged for simp.  Kept declarations keep everything
they refer to.  --keep FILE lists more names (full, or last component) and modules to keep.

With OUT_PREFIX writes
  PREFIX.ranges.tsv          module, first line, last line, live (plain), kind, name, live (fine)
  PREFIX.unranged-live.tsv   live constants without a source range
  PREFIX.keys.tsv            unused parameters / fields of live declarations: lines, constants, kind, owner, name
  PREFIX.guard.tsv           declarations kept only because of the source rules: reason, module, line, name
"""
import argparse, collections, os, re, subprocess, sys, time
from array import array

ap = argparse.ArgumentParser()
ap.add_argument('dump'); ap.add_argument('root'); ap.add_argument('out', nargs='?')
ap.add_argument('--repo'); ap.add_argument('--keep'); ap.add_argument('--top', type=int, default=80)
A = ap.parse_args()
T0 = time.time()


def log(*x):
    print(f'[{time.time() - T0:6.1f}s]', *x, file=sys.stderr, flush=True)


# ---------------------------------------------------------------------------------------------- read the dump
mods = {}; structs = {}
name = []; kind = []; cmod = array('I'); r0 = array('I'); r1 = array('I'); pnames = {}
cnode = array('I')                      # first node of each constant
ref_ptr = array('I', [0]); ref_dat = array('I')
use_ptr = array('I', [0]); use_dat = array('Q')
edg_ptr = array('I', [0]); edg_key = array('Q'); edg_ch = array('I')
meta = []; lits = {}


def key(tok, c):
    t = tok[0]
    if t == 'f': return int(tok[1:]) << 2
    if t == 'p':
        x, y = tok[1:].split('.'); return ((int(x) << 8 | int(y)) << 2) | 1
    return ((c << 24 | int(tok[1:])) << 2) | 2


def flush(buf):
    base = len(ref_ptr) - 1
    cnode.append(base)
    if not buf: buf.append([0, (), (), []])
    loc = {b[0]: base + i for i, b in enumerate(buf)}
    for _, refs, uses, edges in buf:
        ref_dat.extend(refs); ref_ptr.append(len(ref_dat))
        use_dat.extend(uses); use_ptr.append(len(use_dat))
        for k, ch in edges:
            g = loc.get(ch)
            if g is not None:
                edg_key.append(k); edg_ch.append(g)
        edg_ptr.append(len(edg_key))


if A.dump.endswith('.zst'):
    proc = subprocess.Popen(['zstd', '-dc', A.dump], stdout=subprocess.PIPE, text=True, encoding='utf-8')
    src = proc.stdout
else:
    src = open(A.dump, encoding='utf-8')
cur = -1; buf = None; node = None
for ln in src:
    t = ln[0]
    if t == 'r':
        r, _, u = ln[1:].partition('|')
        node[1] = [int(x) for x in r.split()]
        node[2] = [key(x, cur) for x in u.split()]
    elif t == 'E':
        _, k, ch = ln.split()
        node[3].append((key(k, cur), int(ch)))
    elif t == 'N':
        node = [int(ln[2:]), (), (), []]; buf.append(node)
    elif t == 'C':
        if cur >= 0: flush(buf)
        p = ln.rstrip('\n').split(' ', 6)
        cur = int(p[1]); assert cur == len(name), ln
        kind.append(p[2]); cmod.append(int(p[3])); r0.append(int(p[4])); r1.append(int(p[5])); name.append(p[6])
        buf = []
    elif t == 'P':
        pnames[cur] = ln.split()[2:]
    elif t == 'x':
        meta.append(cur)
    elif t == 'n':
        lits.setdefault(cur, []).append(ln[2:].rstrip('\n'))
    elif t == 'M':
        _, i, n = ln.rstrip('\n').split(' ', 2); mods[int(i)] = n
    elif t == 'S':
        p = ln.rstrip('\n').split(' ')
        structs[int(p[1])] = (int(p[2]), int(p[3]), int(p[4]), int(p[5]), p[6:])
if cur >= 0: flush(buf)
cnode.append(len(ref_ptr) - 1)
N = len(name); NN = len(ref_ptr) - 1
ids = {n: i for i, n in enumerate(name)}
if A.root not in ids: sys.exit(f'root {A.root} not in dump')
log(f'{N} constants, {NN} nodes, {len(ref_dat)} references, {len(edg_key)} conditional edges')

# names quoted by metaprograms: exact match, else every constant whose name ends with the quoted name
bylast = collections.defaultdict(list)
for i, n in enumerate(name): bylast[n.rsplit('.', 1)[-1]].append(i)
extra = {}
nlit = nres = 0
for c, ls in lits.items():
    ex = set()
    for l in ls:
        nlit += 1
        if l in ids: ex.add(ids[l]); continue
        for i in bylast.get(l.rsplit('.', 1)[-1], ()):
            if name[i].endswith('.' + l): ex.add(i)
    if ex:
        nres += len(ex); extra[c] = sorted(ex)
print(f'constants {N}; metaprogram constants kept as roots {len(meta)}; quoted names {nlit} -> {nres} references')

keep_names = set()
if A.keep and os.path.exists(A.keep):
    keep_names = set(l.split('#')[0].strip() for l in open(A.keep)) - {''}
modname_to_idx = {n: i for i, n in mods.items()}
kept_by_list = [i for i, n in enumerate(name)
                if n in keep_names or n.rsplit('.', 1)[-1] in keep_names or mods.get(cmod[i]) in keep_names]
base_roots = [ids[A.root]] + meta + kept_by_list

# ---------------------------------------------------------------------------------------------- plain closure
live = bytearray(N)


def add_roots(roots):
    """Marks everything the roots refer to; returns the constants that became live."""
    st = []
    for r in roots:
        if not live[r]:
            live[r] = 1; st.append(r)
    new = []
    while st:
        c = st.pop(); new.append(c)
        for i in range(ref_ptr[cnode[c]], ref_ptr[cnode[c + 1]]):
            r = ref_dat[i]
            if not live[r]:
                live[r] = 1; st.append(r)
        for r in extra.get(c, ()):
            if not live[r]:
                live[r] = 1; st.append(r)
    return new


add_roots(base_roots)
ranged = [i for i in range(N) if r0[i] > 0]


def dead_lines(lv):
    cover = {}
    for i in ranged:
        l = lv[i]; m = cmod[i] << 24
        for x in range(r0[i], r1[i] + 1):
            if l: cover[m | x] = 1
            else: cover.setdefault(m | x, 0)
    return len(cover), sum(1 for v in cover.values() if not v), cover


tot, d0, _ = dead_lines(live)
d1 = d0
print(f'declaration lines {tot}')
print(f'no kernel reference: {sum(1 for i in ranged if not live[i])} ranged declarations, {d0} lines')
log('plain closure done')

# ---------------------------------------------------------------------------------------------- source guard
guard_rows = []; guard_roots = []
if A.repo:
    IDC = ('A-Za-z_\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f'
           '\U0001d49c-\U0001d59f')
    IDENT = re.compile('[' + IDC + '][' + IDC + "0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c]*")
    OPEN = re.compile(r'/-|--'); BLK = re.compile(r'/-|-/')
    RISKY = re.compile(r'to_additive|to_dual|simps|mk_iff|@\[[^\]]*\bext\b|\balias\b|\bderiving\b|reassoc|elementwise|'
                       r'\binitialize\b|\bmacro\b|\bsyntax\b|\bnotation\b|\belab\b|declare_|register_|\binfix[lr]?\b|'
                       r'\bprefix\b|\bpostfix\b|\bmacro_rules\b|\bunif_hint\b|\bopaque\b|\baxiom\b|builtin_|'
                       r'\bcompile_inductive\b|\bextern\b|implemented_by|\bcsimp\b')
    RFLSIMP = re.compile(r'@\[[^\]]*\b(simp|norm_cast|push_cast|defeq|norm_num|grind|fun_prop)\b')
    RFLBODY = re.compile(r':=\s*(by\s+)?(rfl|Iff\.rfl|\.rfl|by\s+rfl)\b')
    IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)\s*$')

    def strip_comments(text):
        out = []; pos = 0; n = len(text)
        while True:
            m = OPEN.search(text, pos)
            if not m:
                out.append(text[pos:]); break
            out.append(text[pos:m.start()])
            if m.group() == '--':
                e = text.find('\n', m.end())
                if e < 0: break
                pos = e
            else:
                depth = 1; p = m.end()
                while depth:
                    mm = BLK.search(text, p)
                    if not mm:
                        p = n; break
                    depth += 1 if mm.group() == '/-' else -1
                    p = mm.end()
                out.append('\n' * text.count('\n', m.start(), p))
                pos = p
        return ''.join(out)

    repo = os.path.realpath(A.repo)
    src_lines = {}                         # module index -> comment-free lines
    imports = {}
    for mi, mn in mods.items():
        p = os.path.join(repo, mn.replace('.', '/') + '.lean')
        if not os.path.exists(p): continue
        text = strip_comments(open(p, encoding='utf-8').read())
        ls = text.split('\n'); src_lines[mi] = ls
        imp = []
        for l in ls[:600]:
            m = IMPORT.match(l.strip())
            if m:
                j = modname_to_idx.get(m.group(1))
                if j is not None: imp.append(j)
        imports[mi] = imp
    log(f'read {len(src_lines)} source files')
    # which modules a module can see (itself and everything it imports, transitively)
    sees = {}
    for m0 in src_lines:
        if m0 in sees: continue
        st = [(m0, 0)]
        while st:
            m, k = st.pop()
            if m in sees: continue
            imp = [j for j in imports.get(m, ()) if j in src_lines]
            while k < len(imp) and imp[k] in sees: k += 1
            if k < len(imp):
                st.append((m, k + 1)); st.append((imp[k], 0))
            else:
                b = 1 << m
                for j in imp: b |= sees[j]
                sees[m] = b
    # source groups: overlapping declaration ranges of one module
    bymod = collections.defaultdict(list)
    for i in ranged: bymod[cmod[i]].append(i)
    G = []                                  # [module, first, last, constants, declared tokens]
    gof = {}                                # constant -> group
    kept_tok = {}                           # module -> tokens in code that stays
    for m, cs in bymod.items():
        ls = src_lines.get(m)
        if ls is None: continue
        cs.sort(key=lambda i: (r0[i], -r1[i]))
        groups = []
        for i in cs:
            if groups and r0[i] <= groups[-1][1]:
                groups[-1][1] = max(groups[-1][1], r1[i]); groups[-1][2].append(i)
            else:
                groups.append([r0[i], r1[i], [i]])
        dead_line = bytearray(len(ls) + 2)
        for g0, g1, mem in groups:
            if any(live[i] for i in mem): continue
            gi = len(G)
            G.append([m, g0, g1, mem, None])
            for i in mem: gof[i] = gi
            for x in range(g0, min(g1, len(ls)) + 1): dead_line[x] = 1
        kept_tok[m] = set(IDENT.findall('\n'.join(l for x, l in enumerate(ls, 1) if not dead_line[x])))
    for m in src_lines:
        if m not in kept_tok: kept_tok[m] = set(IDENT.findall('\n'.join(src_lines[m])))
    log(f'{len(G)} source groups without a kernel reference')
    gtext = lambda g: '\n'.join(src_lines[g[0]][g[1] - 1:g[2]])
    bytok = collections.defaultdict(list)
    restored = bytearray(len(G)); reason = {}
    queue = []
    for gi, g in enumerate(G):
        txt = gtext(g)
        toks = set(IDENT.findall(txt))
        decl = set()
        for i in g[3]:
            last = name[i].rsplit('.', 1)[-1]
            if last in toks or (last.startswith('to') and last[2:3].isupper()): decl.add(last)
        g[4] = decl
        for t in decl: bytok[t].append(gi)
        if RISKY.search(txt):
            reason[gi] = 'generates names or syntax'; queue.append(gi)
        elif RFLSIMP.search(txt) and RFLBODY.search(txt):
            reason[gi] = 'rfl lemma used by simp'; queue.append(gi)
    interesting = set(bytok)
    tokmods = collections.defaultdict(set)
    for m, ts in kept_tok.items():
        ts &= interesting
        kept_tok[m] = ts
        for t in ts: tokmods[t].add(m)
    queued = bytearray(len(G))
    for gi in queue: queued[gi] = 1
    for gi, g in enumerate(G):
        if queued[gi]: continue
        bit = 1 << g[0]
        for t in g[4]:
            if any(sees[x] & bit for x in tokmods.get(t, ())):
                reason[gi] = 'named in code that stays'; queue.append(gi); queued[gi] = 1
                break
    log(f'{len(queue)} groups kept by the source rules directly')
    direct = len(queue)
    while queue:
        new = add_roots([i for gi in queue for i in G[gi][3]])
        todo = set(queue) | {gof[c] for c in new if c in gof}
        queue = []
        for gi in todo:
            if restored[gi]: continue
            restored[gi] = 1
            reason.setdefault(gi, 'used by a kept declaration')
            g = G[gi]; m = g[0]
            newtok = (set(IDENT.findall(gtext(g))) & interesting) - kept_tok[m]
            kept_tok[m] |= newtok
            for t in newtok:
                tokmods[t].add(m)
                for hi in bytok[t]:
                    if not restored[hi] and not queued[hi] and (sees[m] >> G[hi][0]) & 1:
                        queued[hi] = 1; queue.append(hi)
                        reason.setdefault(hi, 'named in code that stays')
    why = collections.Counter()
    for gi, g in enumerate(G):
        if restored[gi]:
            why[reason[gi]] += g[2] - g[1] + 1
            guard_rows.append((reason[gi], mods[g[0]], g[1], name[g[3][0]]))
            guard_roots.extend(g[3])
    _, d1, _ = dead_lines(live)
    print(f'kept by the source rules: {sum(restored)} groups ({direct} directly); lines by reason:')
    for k, v in why.most_common(): print(f'  {v:8d}  {k}')
    print(f'removable: {sum(1 for gi in range(len(G)) if not restored[gi])} source groups, {d1} declaration lines')
    area = collections.Counter()
    for gi, g in enumerate(G):
        if not restored[gi]: area['.'.join(mods[g[0]].split('.')[:4])] += g[2] - g[1] + 1
    print('removable lines by area:')
    for k, v in area.most_common(30): print(f'  {v:8d} {k}')
    log('source guard done')

plain = bytes(live)
roots = base_roots + guard_roots

# ---------------------------------------------------------------------------------------------- fine closure
fine = bytearray(N); liveN = bytearray(NN); liveK = set(); waiting = {}
st = []


def fine_const(r):
    if not fine[r]:
        fine[r] = 1; st.append(cnode[r])
        for x in extra.get(r, ()): fine_const(x)


for r in roots: fine_const(r)
while st:
    g = st.pop()
    if liveN[g]: continue
    liveN[g] = 1
    for i in range(ref_ptr[g], ref_ptr[g + 1]):
        r = ref_dat[i]
        if not fine[r]: fine_const(r)
    for i in range(use_ptr[g], use_ptr[g + 1]):
        u = use_dat[i]
        if u not in liveK:
            liveK.add(u)
            w = waiting.pop(u, None)
            if w: st.extend(w)
    for i in range(edg_ptr[g], edg_ptr[g + 1]):
        k = edg_key[i]
        if k in liveK: st.append(edg_ch[i])
        else: waiting.setdefault(k, []).append(edg_ch[i])
log('fine closure done')
_, d2, cov = dead_lines(fine)
print(f'fine closure: {sum(1 for i in ranged if not fine[i])} ranged declarations unused, {d2} lines '
      f'({d2 - d1} more than the plain closure)')
area = collections.Counter()
for k, v in cov.items():
    if not v: area['.'.join(mods.get(k >> 24, '?').split('.')[:4])] += 1
print('unused lines by area (fine closure):')
for k, v in area.most_common(30): print(f'  {v:8d} {k}')

# unused parameters and fields of live declarations, ranked by what is only there to supply them
linecount = [r1[i] - r0[i] + 1 if r0[i] > 0 else 0 for i in range(N)]
field_owner = {}
for sid, s in structs.items():
    for j in range(s[3]): field_owner[sid * 4096 + j] = (s[0], s[4][j] if j < len(s[4]) else str(j))
rank = []; ldead = 0
for k, ws in waiting.items():
    if k & 3 == 2:
        ldead += len(ws); continue
    if k & 3 == 1 and not fine[(k >> 2) >> 8]: continue
    if k & 3 == 0 and (field_owner.get(k >> 2) is None or not fine[field_owner[k >> 2][0]]): continue
    seenC = set(); seenN = set(); stack = list(ws)
    while stack:
        g = stack.pop()
        if g in seenN or liveN[g]: continue
        seenN.add(g)
        for i in range(ref_ptr[g], ref_ptr[g + 1]):
            r = ref_dat[i]
            if not fine[r] and r not in seenC:
                seenC.add(r); stack.extend(range(cnode[r], cnode[r + 1]))
        for i in range(edg_ptr[g], edg_ptr[g + 1]): stack.append(edg_ch[i])
    w = sum(linecount[c] for c in seenC)
    if k & 3 == 0:
        ow, nm = field_owner[k >> 2]
        rank.append((w, len(seenC), 'field', name[ow], nm, len(ws)))
    else:
        cid, j = (k >> 2) >> 8, (k >> 2) & 255
        pn = pnames.get(cid, [])
        rank.append((w, len(seenC), 'param', name[cid], pn[j] if j < len(pn) else str(j), len(ws)))
rank.sort(reverse=True)
nparam = sum(1 for r in rank if r[2] == 'param')
print(f'supplied but unused: {nparam} parameters, {len(rank) - nparam} fields; '
      f'top by the declaration lines that only serve them:')
for w, n, kd, own, nm, np_ in rank[:A.top]: print(f'  {w:7d} {n:6d}  {kd} {own} :: {nm}  ({np_} suppliers)')
print(f'let/have values inside live declarations that nothing uses: {ldead}')
if A.out:
    with open(A.out + '.ranges.tsv', 'w') as f:
        for i in ranged:
            f.write(f'{mods.get(cmod[i])}\t{r0[i]}\t{r1[i]}\t{plain[i]}\t{kind[i]}\t{name[i]}\t{fine[i]}\n')
    with open(A.out + '.unranged-live.tsv', 'w') as f:
        for i in range(N):
            if r0[i] == 0 and plain[i]: f.write(f'{mods.get(cmod[i])}\t{kind[i]}\t{name[i]}\n')
    with open(A.out + '.keys.tsv', 'w') as f:
        for w, n, kd, own, nm, np_ in rank: f.write(f'{w}\t{n}\t{kd}\t{own}\t{nm}\t{np_}\n')
    with open(A.out + '.guard.tsv', 'w') as f:
        for row in guard_rows: f.write('\t'.join(str(x) for x in row) + '\n')
log('done')
