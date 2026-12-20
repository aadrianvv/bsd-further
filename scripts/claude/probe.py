#!/usr/bin/env python3
"""Find proofs that standard automation closes early.

probe.py SRC VIEW MODULE [--apply DEST] [--min-save N] [--timeout S]

SRC     source tree holding MODULE (read only)
VIEW    directory with the compiled import cone of MODULE (a build.py output or overlay)
MODULE  dotted module name

A copy of the module gets `bsd_probe k` inserted before every top-level step of every tactic proof of a
theorem or lemma.  One compile of that copy reports, for each step, the first standard tactic that closes the
goal there.  For each proof the earliest such step is kept: everything from that step to the end of the proof
can be replaced by the one tactic.  Results go to stdout as JSON lines; with --apply the rewritten source is
written to DEST/<module path>.lean (it still has to be compiled to count).
The caller must hold the Lean lock.
"""
import argparse, json, os, re, subprocess, sys, tempfile, shutil

B = '/home/cinna/.cache/agent-work/bsd-claude'
LEAN = os.environ.get('BSD_LEAN', '/home/cinna/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean')
PROBE_LIB = os.environ.get('BSD_PROBE_LIB', f'{B}/probe/lib')
RADCOM = 'OAI.NumberTheory.BSD.RADCOM'
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|nonrec)\s+)*(theorem|lemma)\s+(\S+)')
OPEN, CLOSE = '([{⟨⦃', ')]}⟩⦄'
BADSTART = ('|', '<;>', ')', ']', '}', '⟩', ',', 'then', 'else', 'with', 'using', 'from', 'at ', '·', '.', '<|', '|>',
            'termination_by', 'decreasing_by', 'where', 'case ', 'next', 'all_goals', 'any_goals', '_ ', '--', '/-', '-/')
BADEND = ('by', '=>', ':=', ',', '(', '[', '{', '⟨', '<;>', '|', '←', 'do', 'fun', '∧', '∨', '+', '-', '*', '→', '↔',
          '=', '≤', '<', '∘', '$', '<|', 'with', 'then', 'else', 'at', 'using', '∣', '·')


def indent(l): return len(l) - len(l.lstrip(' '))


def instrument(lines):
    """Return (new_lines, points) where points[k] = (decl, decl_line, step_line, block_end, first_step)."""
    out, points = [], {}
    inserts = {}          # line index -> probe id
    i, n = 0, len(lines)
    while i < n:
        m = DECL.match(lines[i])
        if not m:
            i += 1; continue
        # find the top-level := of the declaration
        depth, j, found = 0, i, None
        while j < n and j < i + 80:
            l = lines[j]
            if j > i and l[:1] not in (' ', '\t', '') :
                break
            k = 0
            while k < len(l):
                c = l[k]
                if l.startswith('--', k): break
                if c in OPEN: depth += 1
                elif c in CLOSE: depth -= 1
                elif depth == 0 and l.startswith(':=', k):
                    found = (j, k); break
                k += 1
            if found: break
            j += 1
        if not found:
            i += 1; continue
        j, k = found
        if lines[j][k + 2:].strip() != 'by':
            i = j + 1; continue
        # the tactic block
        b = j + 1
        while b < n and not lines[b].strip(): b += 1
        if b >= n or indent(lines[b]) == 0:
            i = j + 1; continue
        base = indent(lines[b])
        e = b
        while e + 1 < n and (not lines[e + 1].strip() or indent(lines[e + 1]) >= base):
            e += 1
        while e > b and not lines[e].strip(): e -= 1
        prev = None
        for s in range(b, e + 1):
            l = lines[s]
            if not l.strip(): continue
            st = l.strip()
            if indent(l) == base and not st.startswith(BADSTART) and (prev is None or not prev.rstrip().endswith(BADEND)) \
                    and e - s >= 1:
                pid = len(points)
                points[pid] = dict(decl=m.group(2), decl_line=i + 1, step=s + 1, end=e + 1, first=(s == b), base=base,
                                   byline=j + 1)
                inserts[s] = pid
            prev = st.split('--')[0] if '--' in st else st
        i = e + 1
    for idx, l in enumerate(lines):
        if idx in inserts:
            out.append(' ' * points[inserts[idx]]['base'] + f'bsd_probe {inserts[idx]}')
        out.append(l)
    return out, points


def add_import(lines):
    last = None
    for i, l in enumerate(lines):
        s = l.strip()
        if re.match(r'^(public\s+)?(meta\s+)?import\s', s): last = i
        elif s and s != 'module' and not s.startswith(('--', '/-')) and last is not None: break
    lines = list(lines)
    lines.insert((last + 1) if last is not None else 1, 'import BsdProbe')
    return lines


def run(src, view, module, min_save=2, timeout=900):
    """Probe one module. Returns a result dict; result['new'] is the rewritten source (list of lines) or None."""
    rel = module.replace('.', '/') + '.lean'
    lines = open(os.path.join(src, rel), encoding='utf-8').read().split('\n')
    inst, points = instrument(lines)
    if not points:
        return dict(module=module, points=0, hits=[], saved=0, new=None, rc=0, errors=[])
    inst = add_import(inst)
    tmp = tempfile.mkdtemp(prefix='probe-', dir=os.environ.get('TMPDIR', '/tmp'))
    try:
        p = os.path.join(tmp, rel); os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'w', encoding='utf-8').write('\n'.join(inst))
        opts = ['-DautoImplicit=false']
        if module.startswith(RADCOM):
            opts += ['-Dbackward.isDefEq.respectTransparency=false', '-Dbackward.inferInstanceAs.wrap.reuseSubInstances=false']
        if os.environ.get('BSD_DEPS'):
            deps = [PROBE_LIB, os.path.realpath(view)] + os.environ['BSD_DEPS'].split(':')
        else:
            deps = [PROBE_LIB, os.path.realpath(view), f'{B}/mathlib/lean'] + \
                   sorted(os.path.join(f'{B}/mathlib/packages', d) for d in os.listdir(f'{B}/mathlib/packages'))
        env = dict(os.environ, LEAN_PATH=':'.join(deps), LEAN_NUM_THREADS='2')
        try:
            r = subprocess.run(['nice', '-n', '19', LEAN] + opts + [rel], cwd=tmp, env=env,
                               capture_output=True, text=True, timeout=timeout)
            outp = r.stdout + r.stderr; rc = r.returncode
        except subprocess.TimeoutExpired as ex:
            o = ex.stdout or ''
            outp = o.decode(errors='replace') if isinstance(o, bytes) else o
            rc = 'timeout'
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    hits = {}
    for m in re.finditer(r'BSDPROBE (\d+) (.+)', outp):
        hits[int(m.group(1))] = m.group(2).strip()
    errors = [l for l in outp.split('\n') if ': error' in l]
    best = {}
    for pid, tac in sorted(hits.items()):
        pt = points[pid]
        key = pt['decl_line']
        if key not in best or pt['step'] < best[key][0]['step']:
            best[key] = (pt, tac)
    res = []
    for key, (pt, tac) in sorted(best.items()):
        save = pt['end'] - pt['step']
        if save >= min_save:
            res.append(dict(decl=pt['decl'], decl_line=pt['decl_line'], step=pt['step'], end=pt['end'], first=pt['first'],
                            tactic=tac, saves=save))
    new = None
    if res and not errors:
        new = list(lines)
        for x in sorted(res, key=lambda x: -x['step']):
            ind = ' ' * indent(lines[x['step'] - 1])
            new[x['step'] - 1:x['end']] = [ind + x['tactic']]
        notice = '/- Modified by the bsd-further project from OpenAI Math, result 386. -/'
        if new[0].strip() != notice:
            new.insert(0, notice)
    return dict(module=module, points=len(points), rc=rc, errors=errors[:5], hits=res,
                saved=sum(x['saves'] for x in res), new=new)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('src'); ap.add_argument('view'); ap.add_argument('module')
    ap.add_argument('--apply'); ap.add_argument('--min-save', type=int, default=2)
    ap.add_argument('--timeout', type=int, default=900)
    a = ap.parse_args()
    r = run(a.src, a.view, a.module, a.min_save, a.timeout)
    new = r.pop('new')
    print(json.dumps(r))
    if a.apply and new:
        d = os.path.join(a.apply, a.module.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(d), exist_ok=True)
        open(d, 'w', encoding='utf-8').write('\n'.join(new))


if __name__ == '__main__':
    main()
