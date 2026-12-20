#!/usr/bin/env python3
"""prune.py REPO PREFIX [--apply] [--keep FILE] [--only-modules FILE] [--no-modules] [--report FILE]

Removes declarations the compiled proof of weakBSD never refers to.  Input: PREFIX.ranges.tsv and
PREFIX.unranged-live.tsv written by live.py from the kernel-level reference dump.

A declaration (theorem, definition, instance, structure ...) is removed when no constant generated from its
source lines is reachable from the root, from metaprogram code, or from a name that metaprogram code quotes.
A module with no reachable constant at all is deleted and its importers import what it imported.
Declarations that generate further names through attributes, and rfl-lemmas tagged simp or norm_cast (dsimp
uses those without leaving a trace in proof terms), are left alone.

--keep FILE   names (full or last component) and modules never to remove, one per line
Without --apply only prints what would change.
"""
import argparse, collections, json, os, re, sys

NOTICE = '/- Modified by the bsd-further project from OpenAI Math, result 386. -/'
RISKY = re.compile(r'to_additive|to_dual|simps|mk_iff|@\[[^\]]*\bext\b|\balias\b|\bderiving\b|reassoc|elementwise|'
                   r'\binitialize\b|\bmacro\b|\bsyntax\b|\bnotation\b|\belab\b|declare_|register_|\binfix[lr]?\b|'
                   r'\bprefix\b|\bpostfix\b|\bmacro_rules\b|\bunif_hint\b|\bopaque\b|\baxiom\b|builtin_|\bcompile_inductive\b')
RFLSIMP = re.compile(r'@\[[^\]]*\b(simp|norm_cast|push_cast|defeq)\b')
RFLBODY = re.compile(r':=\s*(by\s+)?(rfl|Iff\.rfl|\.rfl|by\s+rfl)\b')
SCOPED = re.compile(r'^(open |variable\b|universe |omit |include |set_option |local |attribute \[local|suppress_compilation|noncomputable section|public section|private section|@\[expose\] public section)')
IMPORT = re.compile(r'^(public\s+)?(meta\s+)?import\s+(all\s+)?(\S+)\s*$')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('repo'); ap.add_argument('prefix'); ap.add_argument('--apply', action='store_true')
    ap.add_argument('--keep'); ap.add_argument('--only-modules'); ap.add_argument('--no-modules', action='store_true')
    ap.add_argument('--no-decls', action='store_true'); ap.add_argument('--report')
    a = ap.parse_args()
    repo = os.path.realpath(a.repo)
    path = lambda m: os.path.join(repo, m.replace('.', '/') + '.lean')
    keep = set()
    if a.keep and os.path.exists(a.keep):
        keep = set(l.split('#')[0].strip() for l in open(a.keep)) - {''}
    only = None
    if a.only_modules:
        only = set(l.strip() for l in open(a.only_modules) if l.strip())
    items = collections.defaultdict(list)       # module -> (first, last, live, kind, name)
    for l in open(a.prefix + '.ranges.tsv'):
        m, l0, l1, live, kind, name = l.rstrip('\n').split('\t')[:6]
        items[m].append((int(l0), int(l1), live == '1', kind, name))
    unranged_live = collections.Counter()
    for l in open(a.prefix + '.unranged-live.tsv'):
        unranged_live[l.split('\t')[0]] += 1

    stats = collections.Counter(); area = collections.Counter(); report = {}
    dead_modules = []
    edits = {}                                    # module -> new text
    for m in sorted(items):
        if only is not None and m not in only:
            continue
        p = path(m)
        if not os.path.exists(p):
            continue
        its = sorted(items[m], key=lambda t: (t[0], -t[1]))
        text = open(p, encoding='utf-8').read()
        lines = text.split('\n')
        groups = []                               # [first, last, members]
        for it in its:
            if groups and it[0] <= groups[-1][1]:
                groups[-1][1] = max(groups[-1][1], it[1]); groups[-1][2].append(it)
            else:
                groups.append([it[0], it[1], [it]])
        any_live = any(t[2] for t in its) or unranged_live[m] > 0
        if not any_live and not a.no_modules and m not in keep:
            dead_modules.append(m); stats['dead modules'] += 1; stats['lines in dead modules'] += len(lines)
            area['.'.join(m.split('.')[:4])] += len(lines)
            continue
        if a.no_decls:
            continue
        kill = [False] * (len(lines) + 2)         # 1-based
        removed = []
        for g0, g1, mem in groups:
            if any(t[2] for t in mem):
                continue
            n = g1 - g0 + 1
            txt = '\n'.join(lines[g0 - 1:g1])
            names = [t[4] for t in mem]
            if any(x in keep or x.rsplit('.', 1)[-1] in keep for x in names):
                stats['kept by list (lines)'] += n; continue
            if RISKY.search(txt):
                stats['left: generates names or syntax (lines)'] += n; continue
            if RFLSIMP.search(txt) and RFLBODY.search(txt):
                stats['left: rfl simp lemma (lines)'] += n; continue
            a0 = g0
            while a0 > 1 and re.search(r'\bin\s*$', lines[a0 - 2]) and not lines[a0 - 2].lstrip().startswith('--'):
                a0 -= 1                           # `open X in`, `omit [..] in`, `set_option .. in` before the declaration
            for i in range(a0, g1 + 1):
                kill[i] = True
            removed.append((a0, g1, names[0], mem[0][3]))
            stats['declarations removed'] += 1; stats['lines removed'] += g1 - a0 + 1
            stats[f'  of kind {mem[0][3]}'] += 1
        if not removed:
            continue
        new = [l for i, l in enumerate(lines, 1) if not kill[i]]
        new = drop_empty_blocks(new, stats)
        out, blank = [], False
        for l in new:                             # at most one blank line in a row
            if l.strip() == '':
                if blank:
                    continue
                blank = True
            else:
                blank = False
            out.append(l)
        if out and out[0].strip() != NOTICE:
            out.insert(0, NOTICE)
        edits[m] = '\n'.join(out)
        d = len(lines) - len(out)
        area['.'.join(m.split('.')[:4])] += d
        stats['files edited'] += 1; stats['net lines from edited files'] += d
        report[m] = [(a0, g1, nm, k) for a0, g1, nm, k in removed]

    # whole modules: importers take over the public imports of a deleted module
    imports_of = {}

    def header(m):
        if m not in imports_of:
            res = []
            try:
                for l in open(path(m), encoding='utf-8'):
                    mm = IMPORT.match(l.strip())
                    if mm:
                        res.append((bool(mm.group(1)), bool(mm.group(2)), bool(mm.group(3)), mm.group(4)))
                    elif l.strip() and not l.startswith(('module', '/-', '--', ' ', '-/')) and not IMPORT.match(l.strip()):
                        if not l.strip().startswith('import') and res:
                            break
            except OSError:
                pass
            imports_of[m] = res
        return imports_of[m]

    dead = set(dead_modules)

    def replacement(m, pub, meta, seen):
        """Import lines that stand in for `import m` when m is deleted."""
        res = []
        for p2, meta2, _, x in header(m):
            if not p2:
                continue                           # a private import of m was never visible to its importers
            if x in dead:
                if x not in seen:
                    seen.add(x); res += replacement(x, pub, meta or meta2, seen)
            else:
                res.append((pub, meta or meta2, x))
        return res

    rewired = 0
    if dead and not a.no_modules:
        allmods = []
        for root, _, files in os.walk(os.path.join(repo, 'OAI')):
            for f in files:
                if f.endswith('.lean'):
                    allmods.append(os.path.relpath(os.path.join(root, f), repo)[:-5].replace('/', '.'))
        for extra in ('checks',):
            pass
        for m in allmods:
            if m in dead:
                continue
            text = edits.get(m)
            if text is None:
                text = open(path(m), encoding='utf-8').read()
            lines = text.split('\n')
            if not any(IMPORT.match(l.strip()) and IMPORT.match(l.strip()).group(4) in dead for l in lines[:400]):
                continue
            have = set(IMPORT.match(l.strip()).group(4) for l in lines[:400] if IMPORT.match(l.strip()))
            out = []
            for l in lines:
                mm = IMPORT.match(l.strip()) if len(out) < 400 else None
                if mm and mm.group(4) in dead:
                    for pub, meta, x in replacement(mm.group(4), bool(mm.group(1)), bool(mm.group(2)), set()):
                        if x not in have:
                            have.add(x)
                            out.append(('public ' if pub else '') + ('meta ' if meta else '') + 'import ' + x)
                    continue
                out.append(l)
            if out and out[0].strip() != NOTICE:
                out.insert(0, NOTICE)
            edits[m] = '\n'.join(out); rewired += 1
    stats['importers rewired'] = rewired

    for k in sorted(stats):
        print(f'{stats[k]:9d}  {k}')
    print('by area (lines):')
    for k, v in area.most_common(30):
        print(f'{v:9d}  {k}')
    if a.report:
        json.dump(dict(removed=report, dead_modules=dead_modules), open(a.report, 'w'))
    if a.apply:
        for m, t in edits.items():
            open(path(m), 'w', encoding='utf-8').write(t)
        for m in dead_modules:
            if not a.no_modules:
                os.remove(path(m))
        print(f'applied: {len(edits)} files written, {len(dead_modules) if not a.no_modules else 0} deleted')


def drop_empty_blocks(lines, stats):
    """Remove section/namespace blocks that hold nothing but scoped commands and comments."""
    changed = True
    while changed:
        changed = False
        stack = []                                # (index of opening line, name, only scoped content so far)
        i = 0
        incomment = False
        while i < len(lines):
            s = lines[i].strip()
            if incomment:
                if '-/' in s:
                    incomment = False
                i += 1; continue
            if s.startswith('/-') and '-/' not in s[2:]:
                incomment = True; i += 1; continue
            m = re.match(r'^(?:noncomputable\s+|public\s+|private\s+|@\[expose\]\s+public\s+)*(section|namespace|mutual)\b\s*(\S*)', s)
            if m and not lines[i].startswith((' ', '\t')):
                stack.append([i, m.group(2), True]); i += 1; continue
            m = re.match(r'^end\b\s*(\S*)\s*$', s)
            if m and not lines[i].startswith((' ', '\t')) and stack:
                j, nm, empty = stack.pop()
                if empty and nm == m.group(1):
                    stats['empty sections removed (lines)'] += i - j + 1
                    del lines[j:i + 1]
                    changed = True
                    break
                if stack and not empty:
                    stack[-1][2] = False
                i += 1; continue
            if s and not s.startswith('--') and not (s.startswith('/-') and s.endswith('-/')):
                if lines[i].startswith((' ', '\t')):
                    pass                          # continuation of the previous command
                elif not SCOPED.match(s):
                    for e in stack:
                        e[2] = False
            i += 1
    return lines


if __name__ == '__main__':
    main()
