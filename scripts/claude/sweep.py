#!/usr/bin/env python3
"""sweep.py --list FILE --shard I --of N [--minutes M] [--jobs J]

Runs the proof probe (probe.py) over this shard's modules, applies each rewrite that it finds, and keeps a
rewrite only when the rewritten module still compiles. Sources are edited in place in the checkout; the
compiled objects in out/ are only read. Results: probe-results.jsonl and, at the end, probe.patch.
Needs BSD_LEAN, BSD_DEPS and BSD_PROBE_LIB in the environment.
"""
import argparse, json, os, subprocess, sys, tempfile, shutil, threading, time
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe

RADCOM = 'OAI.NumberTheory.BSD.RADCOM'
ap = argparse.ArgumentParser()
ap.add_argument('--list', required=True); ap.add_argument('--shard', type=int, default=0)
ap.add_argument('--of', type=int, default=1); ap.add_argument('--minutes', type=float, default=280)
ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--min-save', type=int, default=2)
a = ap.parse_args()
mods = [l.split()[0] for l in open(a.list) if l.strip() and not l.startswith('#')]
mods = [m for i, m in enumerate(sorted(mods)) if i % a.of == a.shard]
mods = [m for m in mods if os.path.exists(f'out/{m.replace(".", "/")}.olean')]
t0 = time.time()
lock = threading.Lock()
res = open('probe-results.jsonl', 'a')
deps = os.environ['BSD_DEPS'].split(':')


def compiles(module):
    rel = module.replace('.', '/') + '.lean'
    opts = ['-DautoImplicit=false']
    if module.startswith(RADCOM):
        opts += ['-Dbackward.isDefEq.respectTransparency=false', '-Dbackward.inferInstanceAs.wrap.reuseSubInstances=false']
    tmp = tempfile.mkdtemp(prefix='verify-')
    try:
        env = dict(os.environ, LEAN_PATH=':'.join([os.path.realpath('out')] + deps), LEAN_NUM_THREADS='2')
        r = subprocess.run([os.environ['BSD_LEAN']] + opts + ['-o', os.path.join(tmp, 'm.olean'), rel],
                           env=env, capture_output=True, text=True, timeout=1800)
        return r.returncode == 0, (r.stdout + r.stderr)[:600]
    except subprocess.TimeoutExpired:
        return False, 'timeout'
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def one(module):
    if time.time() - t0 > a.minutes * 60:
        return
    rel = module.replace('.', '/') + '.lean'
    try:
        r = probe.run('.', 'out', module, a.min_save, 900)
    except Exception as e:                      # keep the sweep going
        r = dict(module=module, error=repr(e)[:300], hits=[], saved=0, new=None)
    new = r.pop('new', None)
    r['kept'] = False
    if new:
        old = open(rel, encoding='utf-8').read()
        open(rel, 'w', encoding='utf-8').write('\n'.join(new))
        ok, msg = compiles(module)
        if ok:
            r['kept'] = True
        else:
            open(rel, 'w', encoding='utf-8').write(old)
            r['verify_error'] = msg
    r['secs'] = round(time.time() - t0)
    with lock:
        res.write(json.dumps(r) + '\n'); res.flush()


with ThreadPoolExecutor(a.jobs) as ex:
    list(ex.map(one, mods))
res.close()
rows = [json.loads(l) for l in open('probe-results.jsonl')]
kept = [r for r in rows if r.get('kept')]
print(f'shard {a.shard}/{a.of}: modules {len(mods)}, probed {len(rows)}, with hits {sum(1 for r in rows if r.get("hits"))}, '
      f'kept {len(kept)}, lines saved in kept modules {sum(r["saved"] for r in kept)}')
with open('probe.patch', 'w') as f:
    subprocess.run(['git', 'diff', '--', 'OAI'], stdout=f)
