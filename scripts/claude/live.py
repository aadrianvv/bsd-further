#!/usr/bin/env python3
"""Liveness over a `dump` file.  usage: live.py DUMP ROOT_CONSTANT [OUT_PREFIX]
Computes (1) the plain closure of ROOT over constant references, (2) the closure when structure fields that no
live declaration reads are dropped together with everything only they needed.  Reports dead declarations and
source lines, and ranks unread fields by the lines that die with them."""
import sys, collections
dump, root = sys.argv[1], sys.argv[2]
outp = sys.argv[3] if len(sys.argv) > 3 else None
mods = {}; structs = {}; name = []; kind = []; mod = []; rng = []; buckets = []
meta = set(); lits = collections.defaultdict(list)
cur = None
def ints(s): return [int(x) for x in s.split()]
with open(dump, encoding='utf-8') as f:
    for ln in f:
        ln = ln.rstrip('\n'); tag = ln[:1]
        if tag == 'C':
            _, i, k, m, a, b, n = ln.split(' ', 6)
            i = int(i)
            while len(name) <= i:
                name.append(None); kind.append(None); mod.append(None); rng.append((0, 0)); buckets.append([])
            name[i] = n; kind[i] = k; mod[i] = int(m); rng[i] = (int(a), int(b)); cur = i
        elif tag in 'tv':
            r, _, u = ln[1:].partition('|')
            buckets[cur].append((None, ints(r), ints(u)))
        elif tag == 'f':
            body = ln[2:]; k, _, rest = body.partition(' ')
            r, _, u = rest.partition('|')
            buckets[cur].append((int(k), ints(r), ints(u)))
        elif tag == 'x':
            meta.add(cur)
        elif tag == 'n':
            lits[cur].append(ln[2:])
        elif tag == 'M':
            _, i, n = ln.split(' ', 2); mods[int(i)] = n
        elif tag == 'S':
            p = ln.split(' ')
            structs[int(p[1])] = (int(p[2]), int(p[3]), int(p[4]), int(p[5]), p[6:])
N = len(name); ids = {n: i for i, n in enumerate(name) if n is not None}
if root not in ids: sys.exit(f'root {root} not in dump')
# names quoted by metaprograms: exact match, else every constant whose name ends with the quoted name
bylast = collections.defaultdict(list)
for n_, i_ in ids.items(): bylast[n_.rsplit('.', 1)[-1]].append(i_)
nlit = nres = 0
for c_, ls in lits.items():
    extra = set()
    for l_ in ls:
        nlit += 1
        if l_ in ids: extra.add(ids[l_]); continue
        for i_ in bylast.get(l_.rsplit('.', 1)[-1], ()):
            if name[i_].endswith('.' + l_): extra.add(i_)
    if extra:
        nres += len(extra); buckets[c_].append((None, sorted(extra), []))
roots = [ids[root]] + sorted(meta)
print(f'metaprogram constants kept as roots {len(meta)}; quoted names {nlit}, resolved to {nres} references')
def closure(fieldaware):
    live = bytearray(N); livef = set(); pending = collections.defaultdict(list)
    stack = list(roots); fstack = []
    for r_ in roots: live[r_] = 1
    def act(refs, uses):
        for r in refs:
            if not live[r]: live[r] = 1; stack.append(r)
        for u in uses:
            if u not in livef: livef.add(u); fstack.append(u)
    while stack or fstack:
        while stack:
            c = stack.pop()
            for cond, refs, uses in buckets[c]:
                if cond is None or not fieldaware or cond in livef: act(refs, uses)
                else: pending[cond].append((refs, uses))
        while fstack:
            k = fstack.pop()
            for refs, uses in pending.pop(k, ()): act(refs, uses)
    return live, livef, pending
plain, _, _ = closure(False)
fa, livef, pending = closure(True)
# source lines: only constants with a range count; a line is dead if every ranged constant covering it is dead
def lines(live):
    cover = collections.defaultdict(lambda: [0, 0])   # (mod,line) -> [live, any]
    for i in range(N):
        a, b = rng[i]
        if a <= 0 or name[i] is None: continue
        # a declaration is live if it or any auxiliary constant under its name is live: aux are reached via it
        l = live[i]
        for ln in range(a, b + 1):
            c = cover[(mod[i], ln)]; c[1] = 1
            if l: c[0] = 1
    tot = len(cover); dead = sum(1 for c in cover.values() if not c[0])
    return tot, dead, cover
tot, dead_plain, cov_plain = lines(plain)
_, dead_fa, cov_fa = lines(fa)
ranged = [i for i in range(N) if name[i] is not None and rng[i][0] > 0]
print(f'constants {sum(1 for n in name if n is not None)}  with source range {len(ranged)}  structures {len(structs)}')
print(f'plain closure:       live constants {sum(plain)}  dead ranged decls {sum(1 for i in ranged if not plain[i])}  dead lines {dead_plain} of {tot} declaration lines')
print(f'field-aware closure: live constants {sum(fa)}  dead ranged decls {sum(1 for i in ranged if not fa[i])}  dead lines {dead_fa} of {tot}')
nfields = sum(s[3] for s in structs.values())
deadf = [(sid, j) for sid, s in structs.items() for j in range(s[3]) if sid * 4096 + j not in livef and fa[s[0]]]
print(f'structure fields {nfields}; unread fields of live structures {len(deadf)}')
def agg(cover, depth=4):
    c = collections.Counter()
    for (m, ln), v in cover.items():
        if not v[0]: c['.'.join(mods.get(m, '?').split('.')[:depth])] += 1
    return c
print('dead lines by area (field-aware):')
for k, v in agg(cov_fa).most_common(25): print(f'  {v:8d} {k}')
# rank unread fields by what dies with them
linecount = [max(0, rng[i][1] - rng[i][0] + 1) if rng[i][0] > 0 else 0 for i in range(N)]
rank = []
for sid, j in deadf:
    k = sid * 4096 + j
    seen = set(); st = [r for refs, _ in pending.get(k, ()) for r in refs if not fa[r]]
    while st:
        c = st.pop()
        if c in seen or fa[c]: continue
        seen.add(c)
        for cond, refs, uses in buckets[c]: st.extend(r for r in refs if not fa[r] and r not in seen)
    w = sum(linecount[c] for c in seen)
    s = structs[sid]
    rank.append((w, len(seen), name[s[0]], s[4][j] if j < len(s[4]) else str(j), len(pending.get(k, ()))))
rank.sort(reverse=True)
print('unread fields ranked by declaration lines that die with them (lines, constants, structure.field, providers):')
for w, n, sn, fn, np in rank[:60]: print(f'  {w:7d} {n:6d}  {sn}.{fn}  ({np})')
if outp:
    with open(outp + '.ranges.tsv', 'w') as f:      # every ranged constant: module, first line, last line, live, kind, name
        for i in ranged:
            f.write(f'{mods.get(mod[i])}\t{rng[i][0]}\t{rng[i][1]}\t{int(bool(plain[i]))}\t{kind[i]}\t{name[i]}\n')
    with open(outp + '.unranged-live.tsv', 'w') as f:   # live constants without a source range (generated code)
        for i in range(N):
            if name[i] is not None and rng[i][0] <= 0 and plain[i]: f.write(f'{mods.get(mod[i])}\t{kind[i]}\t{name[i]}\n')
    with open(outp + '.dead.tsv', 'w') as f:
        for i in ranged:
            if not fa[i]: f.write(f'{mods.get(mod[i])}\t{rng[i][0]}\t{rng[i][1]}\t{kind[i]}\t{"plain" if not plain[i] else "field"}\t{name[i]}\n')
    with open(outp + '.fields.tsv', 'w') as f:
        for w, n, sn, fn, np in rank: f.write(f'{w}\t{n}\t{sn}\t{fn}\t{np}\n')
