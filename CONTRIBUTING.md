# Help shorten the weak BSD proof

A useful pull request can be as small as one lemma. A shorter argument, a failed build with a reproducible error, or a check of a proof someone else changed all help.

## Pick a starting point

* **New to this proof?** Browse [open first issues](https://github.com/1337isnot1337/bsd-further/issues?q=is%3Aissue%20state%3Aopen%20label%3A%22good%20first%20issue%22). Look for a file that imports only Mathlib so you can build it on its own.
* **Want a bigger problem?** See [open requests for help](https://github.com/1337isnot1337/bsd-further/issues?q=is%3Aissue%20state%3Aopen%20label%3A%22help%20wanted%22). Check the latest comments for work in progress.
* **Found a different shortcut?** Check the [open PRs](https://github.com/1337isnot1337/bsd-further/pulls) and [issues](https://github.com/1337isnot1337/bsd-further/issues) for the lemma name. A comment or a draft PR helps others see what you're trying. A proof sketch is welcome even if you don't write Lean.

## Check one change

Fork the repository and make a branch from the latest `main`. From the root of your checkout, [Elan](https://github.com/leanprover/elan) selects the Lean version pinned in `lean-toolchain`.

To inspect the size of the proof you only need Lean. The second command lists the local files reachable from the theorem.

```sh
lean --run checks/Closure.lean
lean --run checks/Closure.lean . --list
```

For a proof change, fetch the Mathlib cache once. Then build just the module you're editing. To try the example from [PR #5](https://github.com/1337isnot1337/bsd-further/pull/5), run

```sh
lake exe cache get
lake build OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial
```

A module name is the path with slashes replaced by dots and the `.lean` suffix removed. If you change a statement or an import, try a direct caller too. You can find those with

```sh
git grep -F 'import OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial' -- OAI
```

For a larger change, [the verification notes](STATUS.md#reproduction) list focused checks, the full build and the independent comparator. A focused check is enough to open a PR. Say which commands passed, which failed and what you couldn't run. If you found a failure, include your commit, the command and the first error.

## What makes a useful reduction?

Explain the step that became unnecessary. For example, [starting induction on a line](OAI/NumberTheory/HeckeWeil/Flats/Induction.lean) let us remove a separate construction of a plane. A clearer proof can be worthwhile even when no files disappear.

Two small changes by [aggie7375](https://github.com/aggie7375) show what that looks like. [PR #5](https://github.com/1337isnot1337/bsd-further/pull/5) picks a minimal set of primes, then removes one prime to bound the sum. [PR #6](https://github.com/1337isnot1337/bsd-further/pull/6) keeps two errors over a common denominator so the finite inequality follows in one step.

Keep the theorem, the comparator challenge and the pinned dependencies intact. Preserve upstream notices and mark changes to upstream files. You can copy the first comment from [the induction example](OAI/NumberTheory/HeckeWeil/Flats/Induction.lean). Avoid proof holes, new axioms and new unproved hypotheses. The [endpoint check](checks/Proof.lean) allows only `propext`, `Classical.choice` and `Quot.sound`.

## Optional check before pruning declarations

After committing a pruning change, run
`python3 scripts/check-quoted-removals.py BASE [HEAD]` from the repository root.
This advisory check looks only at tracked Lean sources under `OAI/` in the
two commits. It compares removed declaration headers with retained fully
qualified single-backtick name literals, such as a name passed to `mkConst`
or to a tactic helper. A raw name literal can survive elaboration even when
the declaration it refers to has been removed.

Review each warning: the check masks comments and string literals, but uses
source text rather than Lean's resolver. A moved declaration or a raw name used
for a different purpose can still produce a warning. It misses names inside
string interpolations or assembled at runtime (for example by appending a suffix), and
does not check whether a name is visible in the tactic consumer. No warnings
does not establish that pruning was safe. Build the relevant consumer when
possible. To run the synthetic tests, use
`python3 scripts/test-check-quoted-removals.py`.

## Open the PR

Describe the old and new arguments and link any related issue. Keep unrelated formatting changes separate. You can leave the shared README counts and history to the maintainer.

The PR check compares reachable project modules, lines and bytes before and after your changes. It also flags missing imports, unreachable tracked modules and changes to the comparator challenge. To run it locally after committing, use `scripts/check-imports.sh`. To include a comparison, pass a local base commit, for example `scripts/check-imports.sh main`. The check parses the imports. Only a Lean build checks the proofs.
