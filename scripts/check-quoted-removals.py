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


NON_CODE = re.compile(r"""/-|--|(?<![\w'])r\#*"|"|'(?:\\.|[^\\'\n])'|«""")
COMMENT_EDGE = re.compile(r"/-|-/")


def mask_non_code(source):
    """Blank comments and literals without moving line numbers."""
    chunks = []
    pos = 0
    while match := NON_CODE.search(source, pos):
        start, stop = match.span()
        token = match[0]
        if token == "/-":
            depth = 1
            while depth and (edge := COMMENT_EDGE.search(source, stop)):
                stop = edge.end()
                depth += 1 if edge[0] == "/-" else -1
            if depth:
                stop = len(source)
        elif token == "--":
            end = source.find("\n", stop)
            stop = len(source) if end < 0 else end
        elif token == '"':
            while stop < len(source):
                char = source[stop]
                stop += 1
                if char == "\\":
                    stop = min(stop + 1, len(source))
                elif char == '"':
                    break
        elif token.startswith("r"):
            end_token = '"' + token[1:-1]
            end = source.find(end_token, stop)
            stop = len(source) if end < 0 else end + len(end_token)
        elif token == "«":
            end = source.find("»", stop)
            stop = len(source) if end < 0 else end + 1
        chunks.extend((source[pos:start], re.sub(r"[^\n]", " ", source[start:stop])))
        pos = stop
    return "".join(chunks) + source[pos:]


def references(head):
    # Preselect candidate files with Git, then mask full sources so multi-line
    # comments and raw strings retain their lexical context.
    p = subprocess.run(
        ("git", "grep", "-z", "-l", "-F", "\x60OAI.", head, "--", SOURCE),
        check=False, capture_output=True, text=True,
    )
    if p.returncode == 1:  # no matches
        return
    p.check_returncode()
    for path in p.stdout.rstrip("\0").split("\0"):
        source = mask_non_code(git("show", path))
        for line, text in enumerate(source.split("\n"), 1):
            for ref in RAW.findall(text):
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
