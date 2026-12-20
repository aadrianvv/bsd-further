#!/usr/bin/env python3
"""Warn when removed Lean declarations have retained raw project-name literals.

A preflight for pruning, not a proof or a dependency resolver. Compare two
commits. A single-backtick Name literal need not resolve at Lean elaboration.
"""
import argparse
import re
import subprocess
from collections import defaultdict
from functools import lru_cache

DECL = re.compile(
    r"^\s*(?:(?:@\[.*\]|private|public|protected|meta|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|axiom|opaque)\s+([\w'.]+)"
)
RAW = re.compile(r"(?<!`)`(OAI(?:\.[\w']+)+)")
SOURCE = ":(top,glob)OAI/**/*.lean"
HEADER = re.compile(r"^--- a/(.*\.lean)$")
ABS_NS = re.compile(r"(?m)^\s*namespace\s+(OAI(?:\.[\w']+)+)\s*$")


def git(*args):
    return subprocess.check_output(("git", *args), text=True)


def removed_decls(base, head):
    names = defaultdict(set)
    src = None
    in_hunk = False
    diff = git("diff", "--no-ext-diff", "--no-renames", "--unified=0", base, head, "--", SOURCE)
    for line in diff.splitlines():
        if line.startswith("diff --git "):
            src, in_hunk = None, False
        elif line.startswith("@@ "):
            in_hunk = True
        elif not in_hunk and line.startswith("--- "):
            m = HEADER.fullmatch(line)
            src = m[1] if m else None
        elif in_hunk and src and line.startswith("-") and (m := DECL.match(line[1:])):
            names[m[1].rsplit(".", 1)[-1]].add((src, m[1]))
    return names


def references(head):
    # NUL-delimited git grep avoids ambiguity with punctuation in paths.
    p = subprocess.run(
        ("git", "grep", "-z", "-n", "-F", "`OAI.", head, "--", SOURCE),
        check=False, capture_output=True, text=True,
    )
    if p.returncode == 1:  # no matches
        return
    p.check_returncode()
    for row in p.stdout.rstrip("\n").split("\n"):
        path, line, source = row.split("\0", 2)
        for ref in RAW.findall(source):
            yield path.removeprefix(head + ":"), line, ref


@lru_cache(maxsize=None)
def absolute_namespaces(base, path):
    return ABS_NS.findall(git("show", f"{base}:{path}"))


def source_matches(base, path, declared, ref):
    if declared.startswith("_root_."):
        return ref == declared.removeprefix("_root_.")
    if declared.startswith("OAI."):
        return ref == declared
    ns = absolute_namespaces(base, path)
    return not ns or any(ref.startswith(prefix + ".") for prefix in ns)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", help="commit before pruning")
    parser.add_argument("head", nargs="?", default="HEAD", help="commit after pruning")
    args = parser.parse_args()
    base, head = [
        git("rev-parse", "--verify", "--end-of-options", rev + "^{commit}").strip()
        for rev in (args.base, args.head)
    ]
    names = removed_decls(base, head)
    for path, line, ref in references(head):
        possible = names.get(ref.rsplit(".", 1)[-1], ())
        sources = sorted({src for src, decl in possible if source_matches(base, src, decl, ref)})
        if sources:
            print(f"{path}:{line}: retained quote {ref}; declaration header removed in {', '.join(sources)}")


if __name__ == "__main__":
    main()
