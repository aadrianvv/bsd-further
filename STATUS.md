# Weak BSD reduction notes

This project targets `WeierstrassCurve.Affine.Rat.weakBSD`. For every elliptic curve over the rationals the order of vanishing at one must equal the rank of the rational points. The original challenge, theorem name and three permitted axioms are unchanged.

The baseline is the part of OpenAI Math result 386 reachable from the solution at https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/lean

The first local commit contains that source unchanged. The pinned environment uses Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

## Measurements

| Source revision | Modules | Lines | Bytes | Lines removed |
| --- | ---: | ---: | ---: | ---: |
| Upstream subset, 8ba50cc | 14,694 | 2,088,968 | 80,121,115 | 0 |
| Main, ea30cbe | 14,574 | 2,058,399 | 78,859,531 | 30,569 (1.46%) |
| Shared prime densities, 0fc8dbb6 | 14,453 | 2,031,323 | 77,758,490 | 57,645 (2.76%) |
| Shared pricing formula, 5b50e122 | 14,359 | 2,017,245 | 77,203,280 | 71,723 (3.43%) |
| With source notices, d6e72c44 | 14,359 | 2,018,374 | 77,284,568 | 70,594 (3.38%) |
| Shared analytic and tensor arguments, 74611cf8 | 14,301 | 1,996,886 | 76,447,978 | 92,082 (4.41%) |
| Unused helper lemmas, 9e449597 | 14,301 | 1,995,490 | 76,388,662 | 93,478 (4.47%) |
| Unreferenced statements, 4c4eeb91 | 14,301 | 1,993,700 | 76,311,006 | 95,268 (4.56%) |
| Mellin zero bound, e0ddb669 | 14,301 | 1,993,639 | 76,309,049 | 95,329 (4.56%) |
| Unused lemmas by import graph, 871e428e | 14,301 | 1,991,349 | 76,219,286 | 97,619 (4.67%) |
| Rectangular entropy estimate, d8a2f6e8 | 14,297 | 1,990,316 | 76,180,880 | 98,652 (4.72%) |
| Shared logarithmic derivative, eb00bf2d | 14,297 | 1,990,291 | 76,179,816 | 98,677 (4.72%) |
| Generator comparisons, fffc969b | 14,296 | 1,990,015 | 76,168,993 | 98,953 (4.74%) |
| Direct lattice approximation, c436bbb0 | 14,274 | 1,983,143 | 75,905,262 | 105,825 (5.07%) |
| Real transference, 34315106 | 14,274 | 1,982,946 | 75,895,701 | 106,022 (5.08%) |
| Translation invariance from scores, 9c1f4ba6 | 14,243 | 1,978,152 | 75,707,191 | 110,816 (5.30%) |
| Common coefficient bound, d8d514cc | 14,243 | 1,978,121 | 75,705,817 | 110,847 (5.31%) |
| Induction from a line, 12c50e92 | 14,243 | 1,978,122 | 75,706,038 | 110,846 (5.31%) |
| Single-price volume law, 0b6d7c98 | 14,241 | 1,977,825 | 75,693,673 | 111,143 (5.32%) |
| Direct construction of a line, 068b9e98 | 14,164 | 1,952,629 | 74,734,793 | 136,339 (6.53%) |
| Octahedral representation, 3b87f2bc | 14,164 | 1,952,589 | 74,733,440 | 136,379 (6.53%) |
| Tensor rate hypotheses, 1f7c769a | 14,155 | 1,950,464 | 74,645,322 | 138,504 (6.63%) |
| Unused modularity lemmas, 4f214fd2 | 14,155 | 1,949,531 | 74,611,621 | 139,437 (6.67%) |
| Finite place labels, a1a9cb17 | 14,155 | 1,949,497 | 74,610,164 | 139,471 (6.68%) |
| Direct metric comparison, c3da1929 | 14,155 | 1,949,342 | 74,602,838 | 139,626 (6.68%) |
| Joint convexity, 3dbded56 | 14,155 | 1,949,310 | 74,601,370 | 139,658 (6.69%) |
| Tensor product induction, 5420c15f | 14,154 | 1,949,227 | 74,599,084 | 139,741 (6.69%) |
| Gaussian shifts, 2ead76fb | 14,153 | 1,949,140 | 74,595,832 | 139,828 (6.69%) |
| Tensor widths from label prices, e055d68f | 14,117 | 1,943,886 | 74,385,860 | 145,082 (6.95%) |
| Cartesian Gaussian density, 13544990 | 14,105 | 1,942,423 | 74,334,154 | 146,545 (7.02%) |
| Direct sums of tensor prices, e6a0022e | 14,097 | 1,941,348 | 74,292,723 | 147,620 (7.07%) |
| Direct submodularity, 5ca675c0 | 14,094 | 1,941,163 | 74,285,645 | 147,805 (7.08%) |
| Finite height inequality, f7892cbf | 14,082 | 1,939,110 | 74,201,713 | 149,858 (7.17%) |
| Fixed coordinates, 99a584db | 14,071 | 1,934,204 | 74,013,868 | 154,764 (7.41%) |
| Analytic limits, 1c530da1 | 14,071 | 1,934,049 | 74,006,336 | 154,919 (7.42%) |
| Pullback of scores, e4f1318b | 14,071 | 1,933,988 | 74,002,329 | 154,980 (7.42%) |
| One common tensor factor, 15d82da8 | 14,071 | 1,933,705 | 73,987,454 | 155,263 (7.43%) |
| Minimal prime set by aggie7375, 6f393623 | 14,071 | 1,933,701 | 73,987,618 | 155,267 (7.43%) |
| Single Behrend error by aggie7375, f97a18ca | 14,071 | 1,933,700 | 73,987,590 | 155,268 (7.43%) |
| Three primes in one interval, 168f424a | 14,071 | 1,933,655 | 73,986,643 | 155,313 (7.43%) |
| Unused C14 lemmas, 2c103ffb | 14,071 | 1,933,442 | 73,976,825 | 155,526 (7.45%) |
| Scalar extension, 30439d19 | 14,071 | 1,933,412 | 73,975,545 | 155,556 (7.45%) |
| Zeta from the trivial character, 560dea43 | 14,069 | 1,933,130 | 73,965,630 | 155,838 (7.46%) |
| Principal minors by EpsilonPhoenix, f100a96c | 14,068 | 1,932,842 | 73,954,881 | 156,126 (7.47%) |
| One Gaussian tower by aggie7375, 5ad815f8 | 14,061 | 1,931,800 | 73,915,890 | 157,168 (7.52%) |
| Summing a relation by EpsilonPhoenix, 71c56ad3 | 14,061 | 1,931,797 | 73,915,839 | 157,171 (7.52%) |
| Tuple counting by EpsilonPhoenix, 5f687926 | 14,061 | 1,931,792 | 73,915,937 | 157,176 (7.52%) |
| Right-hand slopes by EpsilonPhoenix, b97a6544 | 14,061 | 1,931,789 | 73,915,830 | 157,179 (7.52%) |
| Modular forms by aggie7375, 2233a2ec | 14,053 | 1,930,632 | 73,868,081 | 158,336 (7.58%) |
| Hemisphere projections, shared moments and finite permutations, 90bf3a18 | 14,051 | 1,929,937 | 73,836,563 | 159,031 (7.61%) |
| Direct imports by EpsilonPhoenix, 93005994 | 14,048 | 1,929,880 | 73,834,776 | 159,088 (7.62%) |
| Graph witnesses by EpsilonPhoenix, 68c17134 | 14,047 | 1,929,835 | 73,833,537 | 159,133 (7.62%) |
| Direct tape price by EpsilonPhoenix, 5a4582c4 | 14,029 | 1,927,227 | 73,732,358 | 161,741 (7.74%) |
| Extension from generators by EpsilonPhoenix, e3ecf0aa | 14,029 | 1,927,196 | 73,731,083 | 161,772 (7.74%) |
| Shared balance bounds by EpsilonPhoenix, 803a3b98 | 14,029 | 1,927,146 | 73,731,181 | 161,822 (7.75%) |
| Parallelograms, Laurent series and bucket permutations, d0f412b8 | 14,029 | 1,926,206 | 73,692,157 | 162,762 (7.79%) |
| Direct public imports, 132dcc3e | 14,018 | 1,926,192 | 73,692,665 | 162,776 (7.79%) |
| GHZ heights from the split identity, 06b7a334 | 14,016 | 1,925,912 | 73,682,598 | 163,056 (7.81%) |
| Mellin transforms in weights one and two, 0d2989c2 | 14,016 | 1,925,837 | 73,680,086 | 163,131 (7.81%) |
| Unused window and price lemmas by EpsilonPhoenix, 1eb2d0ad | 14,016 | 1,925,594 | 73,670,713 | 163,374 (7.82%) |
| Bose integrals at q = 0 by EpsilonPhoenix, 70a78b29 | 14,000 | 1,924,026 | 73,613,349 | 164,942 (7.90%) |
| Diminishing increments from submodularity, adcfdfb2 | 13,998 | 1,923,765 | 73,601,830 | 165,203 (7.91%) |
| Fixed-field compactness and unused estimates, 371cb8cd | 13,996 | 1,923,023 | 73,570,078 | 165,945 (7.94%) |
| Shared Hadamard product and quote valuation, 6aa5bbb1 | 13,995 | 1,922,733 | 73,558,497 | 166,004 (7.95%) |
| MapAPI reduction by EpsilonPhoenix, integrated at c6fae7ea | 13,991 | 1,921,786 | 73,515,882 | 167,182 (8.00%) |
| Restore the representation lemma used by Shadow, f8929401 | 13,991 | 1,921,795 | 73,516,320 | 167,173 (8.00%) |
| Tensor prices, places and analytic proofs, 7c8c78dd | 13,982 | 1,917,054 | 73,328,833 | 171,914 (8.23%) |
| Further unused lemmas by EpsilonPhoenix, integrated at e37b244d | 13,982 | 1,916,837 | 73,319,781 | 172,131 (8.24%) |
| Restore the affine distance import, 570d0bc8 | 13,982 | 1,916,838 | 73,319,836 | 172,130 (8.24%) |
| Finite tap envelope and replay fixes by AntDX316, 63df57a0 | 13,980 | 1,916,468 | 73,306,723 | 172,500 (8.26%) |
| Wire price over the rationals by EpsilonPhoenix, 60ce680e | 13,980 | 1,916,371 | 73,303,614 | 172,597 (8.26%) |
| Hecke–Weil interfaces, grid interpolation and arithmetic, b76a93a9 | 13,963 | 1,911,838 | 73,120,759 | 177,130 (8.48%) |
| Interleaving finite states and sparse grids, 93482c82 | 13,962 | 1,911,273 | 73,095,137 | 177,695 (8.51%) |
| Tensor, matching and interval simplifications, 8a4ef91d | 13,962 | 1,909,755 | 73,037,831 | 179,213 (8.58%) |
| Rotation, clock and ramp estimates, b2b1beca | 13,961 | 1,909,418 | 73,024,511 | 179,550 (8.60%) |
| Price increments and quarter bound, bdc77f2f | 13,961 | 1,909,341 | 73,021,371 | 179,627 (8.60%) |
| Shared thermal formula, 855345a3 | 13,946 | 1,906,410 | 72,901,957 | 182,558 (8.74%) |
| Forecast and cyclotomic lift, b2d11e1b | 13,945 | 1,906,349 | 72,899,773 | 182,619 (8.74%) |
| Direct sector bounds and PRs #52–53 | 13,937 | 1,904,326 | 72,811,358 | 184,642 (8.84%) |
| Radial Bose density, d4f25ce4 | 13,934 | 1,903,682 | 72,788,693 | 185,286 (8.87%) |
| Region and pencil laws, local matrices and Cat.Stack | 13,934 | 1,902,805 | 72,748,909 | 186,163 (8.91%) |
| Gaussian mixture and pruning in PR #56 | 13,928 | 1,902,319 | 72,730,485 | 186,649 (8.93%) |
| Nonvanishing from the collision bound | 13,905 | 1,900,625 | 72,668,557 | 188,343 (9.02%) |
| Two tower sections and fewer height laws | 13,902 | 1,899,895 | 72,638,037 | 189,073 (9.05%) |
| Direct calls in modularity and restriction proofs | 13,896 | 1,899,151 | 72,608,923 | 189,817 (9.09%) |
| Uniform kernel bound and shorter assembly | 13,884 | 1,897,121 | 72,527,394 | 191,847 (9.18%) |
| Direct degrees, Hecke actions and Gibbs sums | 13,881 | 1,896,247 | 72,493,658 | 192,721 (9.23%) |
| Direct lane construction, splitting and rank tests | 13,869 | 1,895,221 | 72,457,846 | 193,747 (9.27%) |
| Integral boxes, pencil kernels and Wick expansion | 13,848 | 1,892,382 | 72,351,887 | 196,586 (9.41%) |
| Volumes, ranks and positive dimensions | 13,830 | 1,889,901 | 72,259,800 | 199,067 (9.53%) |
| Rank routes and local factorization | 13,829 | 1,889,192 | 72,246,989 | 199,776 (9.56%) |
| Weight raising, capacity and binary matching | 13,826 | 1,888,134 | 72,205,629 | 200,834 (9.61%) |
| Real Gram rank and determinant cancellation | 13,826 | 1,887,944 | 72,201,714 | 201,024 (9.62%) |

These are cumulative physical source counts, including blank lines and comments. Lake's import parser follows each local module once, starting at the comparator solution. Mathlib, tests, the separate challenge and build tools are excluded. The counts measure source length. They give no estimate of kernel term size or build time.

## Where the savings came from

* The new argument transports the local polynomials and compares multiplicative coefficients on prime powers. It reuses the modular form that supplied the continuation. The older geometric route to the coefficient identity falls outside the import graph.
* The rank argument uses the short-model point bound at the actual order of vanishing. This avoids passing through arbitrary smaller families, independence modulo torsion and several packaged versions of the two bounds. The analytic estimates now use the same modular continuation as the lower argument.
* At the first checkpoint, inlining single-use proof applications in the lower-bound assembly reduced 754 declarations to 252 and 6,523 lines to 1,888. Shared arguments retained names. The 71.1% change applies to this assembly alone.
* The polynomial tactic uses one signed evaluation and direct identities in place of a general quadratic-extension evaluator. At that checkpoint the two central modules went from 764 to 522 lines. Five affected files together lost 243 lines.
* An earlier commit removed 1,368 imports. Each had an earlier retained import providing the same module through public edges with the required visibility.
* The Chebotarev calculation uses the cyclic character estimate from modularity. Enlarging the finite quotient by a cyclotomic coordinate makes the exceptional part of each fiber arbitrarily small. The upper and lower estimates also share the short-interval Rankin bound.
* Two differences of the same integrated prime sum give the triangular weights for the upper bound. A bound on the first difference controls its Laplace transform. The analytic argument now continues the equation L′ = GL for the modular L-function, using the full Euler logarithm, including the bad primes.
* Both rank bounds now start with the same arithmetic price construction. Restricting the larger space to the required dimension and using configurations without script tokens supplies the upper proof. The archimedean estimate holds pointwise, so it can be averaged directly.
* The upper bound uses the lower argument’s Haar distribution theorem to find two primes with close logarithms and prescribed trace angles. Both analytic estimates apply to the given L-function. A single Mellin continuation supplies its Euler series and the growth estimate for the completed function.
* One tensor rate space serves both uses of the width formula. This drops a second copy of the tensor definitions, theorems about changes of field, and the transport between the two copies.
* The row for d6e72c44 counts 1,129 modification notices. Each later count includes all notices present in that revision.

## Verification boundary

The last full build checked here was at [fd534782](https://github.com/1337isnot1337/bsd-further/commit/fd5347821c0f9899e337c784f84dd8e1d86f8040). The current revision still needs a joint build and an independent Comparator run. The unproved declaration in the separate comparator challenge is the original specification. It is never imported by the solution.

The local checks used the pinned Lean compiler directly with cached Mathlib artifacts. Lake resolved the target and sample imports with local package overrides. The clean Lake build commands below describe reproduction, and were not run end to end.

* The endpoint test makes modularity, the arithmetic result and the short-model lower bound explicit hypotheses. The checked proof used the real short-model construction and the actual continuation and prime-power lemmas. Its axiom report listed only propext, Classical.choice and Quot.sound. A separate check unfolded the target into the meromorphic continuation, agreement with the L-series for real part greater than 3/2 and the order equality.
* The assembly check compares the types and proof terms of 80 declarations with the corresponding expressions from the original proof, after expanding intermediate calls. It substitutes the rational zeta input, expands the shared table construction and checks the eight arguments to the new Haar proof. The comparison excludes the individual providers and the body of the new Haar proof.
* Lean checked the prime-pair construction, the shared Mellin continuation and the new rank argument. The axiom reports on arithmetic_of_window and bounds_of_estimates list only propext, Classical.choice and Quot.sound. The window estimates are hypotheses of these theorems.
* The arithmetic replay checked the 30 modules needed by Lamp, Cusp and Shoal, exercising 183 tactic calls. Six more identities from Endgame, Grotto and Turn passed in isolation. Those three entire modules were outside the replay. The seven sampled arithmetic declarations and six identities reported only propext, Classical.choice and Quot.sound.

* The 137-module dependency graph of logChebot compiled. All six axiom checks in the prime density test passed. The shared Rankin bound passed the two application tests and three axiom checks.
* The scalar estimate, triangular window bound and continuation equation passed Lean. The shared tensor rate conversion and width formula passed with the same three axioms. The price restriction and pointwise estimate were tested with parts of their inputs supplied as hypotheses. Their complete integration remains unchecked.
* Lean checked both tropical solvers through their shared certificate code, the general grid proof and the local tensor argument. It also checked the Fricke transform and its callers through the score formula. The revised local model passed focused checks. Two lemmas about the reduction at a prime were tested with an existing bad-reduction lemma as a hypothesis.
* Two static passes (845972b5 and 81919fa4) removed 2,434 lemmas. Each name occurred only in its own declaration. Lean parsed every removed declaration as one command. The passes excluded attributed declarations. After 1,095 new source notices the net saving was 10,752 lines. This check cannot detect a use through a dynamically constructed name.
* A follow-up scan after the earlier cuts removed 236 further unreferenced declarations. Lean parsed them individually. The import headers stayed unchanged, so the count uses the previous list of reachable modules. Downstream elaboration remains unchecked.
* A scan of the remaining source identified 285 further unreferenced lemmas. Each deletion parsed as one declaration, including any attached documentation. The final name searches covered the entire solution, tests and scripts. No imports changed.
* An earlier version used the upper bound to prove nonvanishing for the given L-function to the right of the critical line. The lower argument uses the functional equation for the chosen Mellin transform. This removes an extra argument for arbitrary completions. Lean checked the two analytic arguments and the conditional endpoint.
* For this batch Lean parsed 549 deletions as single declarations and confirmed all 36,924 distinct local import edges. Each name was absent from the rest of its module, all transitive importers, tests and scripts. Other modules can still use unrelated lemmas of the same name. This is a static check.
* The rectangular argument uses subadditivity across columns and the average entropy and price of a block. Dropping the unused single-column argument freed four more modules. The revised Mark, Shard and Capacity passed Lean together with selected dependencies. The entire chain of importers remains to be checked.
* The Mellin proof now combines the exponential and gamma derivatives with a single product rule. Lean checked the three revised modules and the Hasse–Weil bound using cached imports.
* The generator comparison interface no longer asks for a bound for arbitrary sums of local maps. This drops a factorial estimate. Lean checked Sum and GetsAPI in isolation. The implementation and its users still need a joint replay.
* A dual ticket gives four bounded tables. Applying lattice transference to their columns yields the crossing rule directly and eliminates 22 modules. Lean checked the complete replacement in Square with its real imports. The axiom report on TensorPrice.of_estimates listed only propext, Classical.choice and Quot.sound. The final assembly with all diagonal estimates remains unchecked.
* Both remaining applications of transference use the real theorem. Lean checked the revised declaration and proof modules. This removes a separate argument for complex periods.
* Only translation invariance is needed from the nonarchimedean law. It follows by applying the score identity at each price. This drops the separate strip bound and 31 modules. Lean checked the new derivation and the revised interfaces together with the generator imports. The remaining volume implementation and its users still need a replay.
* The complex and nonarchimedean coefficient estimates now share a finite Fourier argument. Lean checked the common theorem and both specializations with warnings treated as errors. The checks reported only the three standard axioms. The two complete caller files have yet to be replayed.
* The box construction needs only positive dimension. Lowering the induction threshold lets the proof take a line as its base case. This revision still obtains the line by restricting a plane. Lean checked the induction and restriction with the actual price definitions and a simplified model of the scale hypotheses.
* The only law used for these volume estimates is a point mass. Evaluation at that price eliminates the bounded-function and continuity arguments. Lean checked the interfaces and selected volume identities. Several inequality checks used the underlying price bounds as hypotheses.
* A pigeonhole argument gives an edge of positive length. Rescaling segments through its endpoints and taking a limit gives the real line. Induction now gives all finite dimensions without constructing a plane separately. This supersedes the lattice argument in c436bbb0. Lean checked the new line proof and the price laws and reported only the three standard axioms. The check in [Line.lean](checks/Line.lean) makes the wire geometry input explicit. A separate induction test used simplified scale hypotheses. The full assembly remains unchecked.
* The modularity argument uses the kernel, trace and determinant. Embedding the coefficients in the complex numbers preserves all three, so the proof can omit conjugation to a unitary representation. Lean checked Silk and Might and the changed constructor in Fern. The rest of Fern was outside the test.
* The remaining clients use the flat law, the price correspondence and the convexity bound. Removing the recession and planar profile results drops nine modules. Lean checked the revised price interface. The other removals were checked against the import graph and callers.
* Lean parsed each of the 220 deleted lemmas as a single declaration. We checked the names against every transitive importer and the tests. These are static checks. The callers still need to be elaborated.
* The supplied finite place labels already give the required conclusion. Lean checked the three revised modules. The statements about places, the posting rule and its norm formula reported the three standard axioms.
* The line argument needs the squared distance estimate alone. The sector argument now proves that estimate directly. The extension theorem handles the unmarked metrics used here. Lean checked all four modified files as well as the realization and geodesic arguments with cached dependencies.
* The coupling proof fixes one coordinate, applies induction on the others and increases a shift until the two bounds agree up to an arbitrary error. The contributor checked the new proof in Lean and reported the three standard axioms.
* The proof now uses Mathlib induction on tensor products directly. The contributor checked the imports and four caller modules in Lean. The remaining callers have not yet been replayed.
* The contributor compiled Bessel, Poisson, Lattice, Point and Theta in order against cached dependencies. The four checked declarations used only the three permitted axioms.
* Lean checked the exact mask, triangle, Gaussian tie and width arguments together and tested the two applications with the flat and joint width laws supplied as hypotheses. The five axiom checks found only the three permitted axioms. Integration is still in progress.
* The contributor compiled Density and tested the three arguments from its caller in isolation. The ideal evaluation used only the three permitted axioms. The whole caller still needs a replay.
* Lean checked the conversion to logarithmic prices with the existing flat equality as a hypothesis. The axiom check showed only the standard three. The new import for the shared expansion and downstream users still need a replay.

* Lean checked the new line construction together with the actual dimension induction in `checks/Assembly.lean`. This check assumes the price geometry, feedback, speed, diagonal and barrier interfaces. The combined theorem, induction and line used only the three permitted axioms. The full replay must still construct those interfaces.
* The new proof uses a mask on shared labels. Lean checked the submodularity proof in isolation and compiled the label price conversion and both checks in checks/Rates.lean. The full flat law and its callers still need a replay.
* Both pricing arguments now use a finite height inequality directly. A combined Lean test checked Anchor.balance, Barrier.obstruction and Seed.done with the existing width bounds supplied as hypotheses. All three used only the permitted axioms. The production imports and remaining consumers still need verification.
* A dual basis replaces the general construction of frames on covers. The contributor compiled the new theorem and its full caller MCurveGalois with cached dependencies. The theorem uses only the three permitted axioms.
* Only the weighted prime estimate and the locally uniform limit are needed. The contributor compiled both edited modules and their two direct callers against cached dependencies.
* The contributor compiled both score and width interfaces and checked the four proof bodies together with their dependencies. The pullback theorem used only the three permitted axioms. The previous reductions also passed full module checks for Triangle, FlatLaw and Convert before the score update.
* The argument needs the same factor of length one on both sides, which preserves the gap. Lean checked the gap calculation with abstract inputs. The restriction and alignment changes have a source-level usage audit only. The complete modules still need a replay.
* In [PR #5](https://github.com/1337isnot1337/bsd-further/pull/5), [aggie7375](https://github.com/aggie7375) chose a minimal finite set whose weighted prime sum exceeds the threshold. Removing any one term bounds the excess by one. The full SmallPolynomial module passed Lean and exists_many used only the three permitted axioms.
* In [PR #6](https://github.com/1337isnot1337/bsd-further/pull/6), [aggie7375](https://github.com/aggie7375) kept both error terms over a common denominator until the limit step. Lean checked Triangle and its direct caller FlatLaw. Both Triple.tri and WidthConvex.flat used only the three permitted axioms.
* The prime number theorem already gives enough primes in a single log interval for three to share an integral trace and a phase ball. This removes the separate summability argument. Lean checked the changed Triple module and its Density caller with cached dependencies. Both axiom checks passed.
* Removed 36 unused lemmas and two unused fields of Drum.Primitives, including their exports and proofs. Lean parsed the affected declarations and the reference audit found no consumers. The changed C14 modules still need elaboration.
* The composite now follows by cancelling two successive extensions of scalars. The linearization acts on pure tensors by definition. Lean checked the complete IsBC module with the pinned Mathlib cache.
* The trivial character gives the zeta moment from the existing ideal sum. Two modules of independent Euler product machinery disappear. Lean checked the twelve retained changed modules and five callers, including Poisson and Xi, with cached dependencies.
* In [PR #10](https://github.com/1337isnot1337/bsd-further/pull/10), [EpsilonPhoenix](https://github.com/EpsilonPhoenix) derived the principal minor formula directly from two Mathlib determinant identities. The separate Compound module is gone. We compiled Fermion and checked the axioms of its 22 public theorems. The contributor also built Energy and Wick.
* [PR #9](https://github.com/1337isnot1337/bsd-further/pull/9) by [aggie7375](https://github.com/aggie7375) removed seven modules. The admissible tower already provides the two factors needed for each flip. The contributor rebuilt Gaussian.Focus and reported only the three permitted axioms for Dup.factor, Gaussian.upgrade and Focus.api. The merged import graph passed our checks.
* In [PR #11](https://github.com/1337isnot1337/bsd-further/pull/11), [EpsilonPhoenix](https://github.com/EpsilonPhoenix) used the membership proofs in Finset.attach to apply the Mathlib sum lemma directly. Lean checked SectionEval, and the axiom checks for sum and decompose passed.
* In [PR #14](https://github.com/1337isnot1337/bsd-further/pull/14), [EpsilonPhoenix](https://github.com/EpsilonPhoenix) counted the tuples that miss at least one event. Any remaining tuple gives a hitting set. Lean checked Graph and five axiom reports, including greedy and Web.exists_hits.
* In [PR #15](https://github.com/1337isnot1337/bsd-further/pull/15), EpsilonPhoenix used Mathlib’s translation rule for right-hand neighborhoods. Lean checked Dini. Upper.slope and Upper.segment use only the three permitted axioms.
* In [PR #12](https://github.com/1337isnot1337/bsd-further/pull/12), [aggie7375](https://github.com/aggie7375) used a common transcendence basis to compare two number field embeddings. Sampling the norm of a modular form at level one also gave a shorter proof of finite dimensionality. The contributor reported a focused build of the changed modules and their direct callers. We checked extend_embedding separately with the file’s Mathlib imports. It used only the three permitted axioms.
* Lean checked the nine revised modules in 90bf3a18. The sphere argument projects each open hemisphere onto a hyperplane and recovers points by normalization. The Laplace proof shares a polynomial approximation lemma with the zeta proof. A permutation of the source realizes the existing maximal coupling, so Empirical and Mismatch are gone. The 26 modules downstream of Couple were checked for references only.
* [PR #16](https://github.com/1337isnot1337/bsd-further/pull/16) by [EpsilonPhoenix](https://github.com/EpsilonPhoenix) removed two files that only forwarded imports and a third that proved Striped.via_mask. We checked the imports and found no remaining references to the lemma. The builds of Ashore and Veil remain open.
* In [PR #17](https://github.com/1337isnot1337/bsd-further/pull/17), EpsilonPhoenix specialized the general graph witnesses to ordinary powers. The contributor reported that 16 modules compiled and ten axiom checks passed. The merged import graph passed our check.
* In [PR #18](https://github.com/1337isnot1337/bsd-further/pull/18), [EpsilonPhoenix](https://github.com/EpsilonPhoenix) computed the tape price from the two taps and the base using scalar_eq. That argument removed 18 modules. The contributor reported successful builds through PanelProof and eight axiom checks.
* EpsilonPhoenix shared the extension argument for generators in [PR #19](https://github.com/1337isnot1337/bsd-further/pull/19) and the two balance proofs in [PR #20](https://github.com/1337isnot1337/bsd-further/pull/20). The contributor reported builds of both extension proofs and their direct callers, then 14 modules for the balance change.
* Lean checked Rigidity, both revised Laurent series modules, TaylorSeries and Partition. The parallelogram proof tests derivatives of the norm on the two diagonals. The Laurent series proof uses Mathlib’s criterion for a Hahn series to be a unit. Numbering the elements of each bucket lets permutations act on the bucket labels alone.
* Eleven modules contained only public imports and comments. We expanded the imports in place and compared all 20 callers against that expansion. This saved 14 lines and added 508 bytes, including the source notices. No proof bodies changed.
* The split identity gives the height of a GHZ tensor directly. Nonnegativity follows from the width and the cost constant, so the intermediate rate comparison is gone. A clean Lake build of Parity.Sublinear and Score.Direct passed. In a separate local build, Price.fold, Price.sc_direct and ExactPrice.height_ghz used only the three permitted axioms.
* Cadence and Embers now share the Mellin transform calculation for a Fourier expansion. Mathlib supplies differentiability of the completed L-function in both weights. Lean checked the two modules in sequence.
* In [PR #21](https://github.com/1337isnot1337/bsd-further/pull/21), EpsilonPhoenix removed 55 unused lemmas from Loc.Window and Price.View.Basic. The contributor reported rebuilding both modules and their direct callers.
* Every use of the Prism kernel had q = 0. In [PR #26](https://github.com/1337isnot1337/bsd-further/pull/26), EpsilonPhoenix summed the geometric series for that case and integrated the resulting density directly. This also removed the last two Mask modules left over from #18.
* For nested nonempty sets, the smaller set gains at least as much width when we add the same point to both. If the point already belongs to the larger set, monotonicity suffices. Otherwise the claim follows from submodularity of the label price. This removes the detour through Screen.Margin and Screen.Chart.
* In the compactness proof the field and absolute value stay fixed. Each price law passes to the limit coordinate by coordinate. This saves 196 lines. The remaining 546 lines came from the unused polygon proof and estimates in Separation and TPM.Basic. Lean checked all five edited modules with cached dependencies.
* The zeta proof now uses the Hadamard product from HeckeWeil.E1, counting zeros with their multiplicities. Lean checked seven modules through Energy.Zeta and DES.Wave. The axiom reports for packet_card, partial_limit, explicit, Scalar.bound and reflect_z contained only the three permitted axioms. In the capacity proof, applying expBot to the existing quoteVal gives the required valuation. Nine modules through TPM.Resource passed a separate check.
* The callers in Tape.ImageRate and Tape.BetaLower use three of the 58 results in MapAPI. In [PR #27](https://github.com/1337isnot1337/bsd-further/pull/27), EpsilonPhoenix kept those three and removed four modules. The contributor reported six successful module builds and checked the axioms of mapAPI and integralAPI.
* An earlier deletion in 871e428e broke HMeasure. The Shadow metaprogram looks up `opackOn_rep` by name. Restoring the original nine lines fixed the twelve missing-constant errors. Lean then checked Opack, HMeasure, HPerm and Tape.
* The tensor price proof now uses the growth bound directly, and the finite-place argument uses Mathlib’s completions. The q-Pochhammer proof recovers interior values by the Cauchy integral. In the elliptic curve calculations, clearing denominators replaced the Laurent polynomial tactic. These changes and the smaller cuts in 21085ebf saved 4,741 lines. Focused checks included 34 price modules and the elliptic curve identities. The full proof still needs a joint build.
* [PR #30](https://github.com/1337isnot1337/bsd-further/pull/30) by EpsilonPhoenix removed 57 unused lemmas. The place-value rewrite had already removed ten of them. The other 47 saved 217 lines across Grid.SPD and three matrix modules. The contributor reported builds of the edited modules and callers.
* At 371cb8cd a Lake build of the changed arguments and selected callers passed, including TPM.Capacity, Sep.PanelProof, Gaussian.Focus, Comparison, Partition, Embers and both elliptic curve expansion modules. The call to Gaussian.Focus.api used in Join also compiled. All 22 axiom reports at this revision used only `propext`, `Classical.choice` and `Quot.sound`. Later changes to these dependencies have separate focused checks.
* After 74611cf8 removed the import of Cube.Plane, Cube.Base lost the lemmas for distances along an affine line. Lean checked Cube.Base after we imported Mathlib.Analysis.Normed.Affine.AddTorsor directly.
* In [PR #33](https://github.com/1337isnot1337/bsd-further/pull/33), [AntDX316](https://github.com/AntDX316) took the supremum over the finite set of placements and used convexity to obtain each tap. The same PR repaired callers in Padding, Song, TPM.Seed, the permutation estimates and Join. The contributor reported a successful incremental build of WeakBSD and a three-axiom endpoint check on e3ca2442, based on 70a78b29. That build predates the later changes on main. We updated the comparison script for the renamed Haar trace helper. Its abstract wiring check passed for 253 declarations.
* The only caller of the wire estimate uses the cold tariff over ℚ at unit scale and zero offsets. In [PR #32](https://github.com/1337isnot1337/bsd-further/pull/32), EpsilonPhoenix specialized the proof to those parameters. The contributor reported builds through PanelProof and three axiom checks. The combined source passed the import check. The full theorem on this revision and the independent comparator remain unchecked.
* EpsilonPhoenix removed unused fields and helpers from the Hecke–Weil interfaces in [PR #35](https://github.com/1337isnot1337/bsd-further/pull/35). In [PR #37](https://github.com/1337isnot1337/bsd-further/pull/37) they traced the callers of the capacitor and refraction constructions and kept only the arguments those callers use. They reported builds of 24 and nine targets respectively. The axiom checks on the image, map and integral proofs in #35 returned only the three permitted axioms.
* At b76a93a9, the price argument applies the finite grid estimate with zero error to get joint convexity. Wire prices now use the same crossing proof as the rank argument. Polynomial identities use paired evaluations and Lean’s ring reasoning. The tensor and arithmetic changes passed focused checks, including a 150-module build through Capacity on ebcae7b3. The checks for Caption and two Endgame calculations used isolated tests. The combined source passed the import check.
* The crossing proof needs a positive growth rate for the logarithm of the state count. It never uses the value of that rate. In [Energy](OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Energy.lean), placing the occupied modes of each input in a separate residue class gives a lower bound on growth. A finite generating function gives the upper bound. We round three energies and recover the fourth by reflection. Lean checked the dimension theorem and [its caller](OAI/NumberTheory/RankCircuits/PriceGeometry/Crossing.lean). Both axiom reports list only the three permitted axioms. The sparse grid now uses the same exterior decomposition in both segment arguments. The combined import check passed.
* [PR #41](https://github.com/1337isnot1337/bsd-further/pull/41) shortened local proofs across 82 files. The files match the [successful build](https://github.com/1337isnot1337/bsd-further/actions/runs/50594059851). In [PR #42](https://github.com/1337isnot1337/bsd-further/pull/42), kdreagle removed 97 unused tensor lemmas. They reported builds of 39 targets and checked the axioms of 530 retained theorems.
* orda-aska pruned unused lemmas about [intervals](https://github.com/1337isnot1337/bsd-further/pull/43), [profiles](https://github.com/1337isnot1337/bsd-further/pull/44), [atlases](https://github.com/1337isnot1337/bsd-further/pull/45) and [tray products](https://github.com/1337isnot1337/bsd-further/pull/46). They reported successful builds of each edited file and its direct callers. The matching argument now handles zero copies, so the proof of balance can use it directly. The norm identity follows by density from the estimate at differentiability points. These changes passed focused Lean checks and the combined import check.
* In [PR #38](https://github.com/1337isnot1337/bsd-further/pull/38), aksbhaskar changed the conditional endpoint check to inspect the theorem’s axioms directly. It rejected a test with an extra axiom even when a clean report appeared first. The generated theorem passed with the three permitted axioms after rebuilding the arithmetic and continuation dependencies. It still takes modularity and both rank inputs as hypotheses. [PR #39](https://github.com/1337isnot1337/bsd-further/pull/39) fixed the counter’s option parsing. The list of reachable files matched the tracked sources.
* [PR #47](https://github.com/1337isnot1337/bsd-further/pull/47) removed eight unused lemmas about measure tails. orda-aska reported Lean builds of the file and all 13 direct callers. The import check passed.
* The midpoint proof now uses the limit of the folding process. The complex tent transform follows from the real ramp transform by analytic continuation. Two clock readings suffice for the fee estimate. Focused Lean checks passed, including the clock argument through ResetProof.
* The upper rank argument only needs infinitely many rotations. A finite group would force the identity to occur and give a rational square root of a prime. The lower bound still uses the Rankin estimate. The Haar and moment proofs passed Lean, and the abstract comparison covered 253 declarations. The revised C07 and lower bound still need a joint build.
* [The build at 3968add4](https://github.com/1337isnot1337/bsd-further/actions/runs/50594011357) caught a missing import for the affine distance formulas in Flats.Euc.Parallel. The formulas are imported directly at de761c67.
* At bdc77f2f, submodularity bounds a price increment directly. The quarter bound uses the square of the element supplied by the outside condition. The focused checks covered the tensor price argument through its application in TPM and the quarter bound through Center. The seven axiom reports used only the three permitted axioms.
* [The focused rebuild](https://github.com/1337isnot1337/bsd-further/actions/runs/50597651900) passed for Parallel, Beacon, Orientation and Flats.Proof with the affine import on top of 3968add4. The edited file matches de761c67.
* The Prism proof now compares the price of a finite box with its sector price in both directions. The two Bose measures agree on single hinges, so the rank proof’s thermal formula applies to each wire. This removes 15 modules and 2,931 lines. Lean checked the price conversion, the shared formula and the eight wire modules through `Wire.Conclusion` with the removed files absent. The import check passed on the merged sources.
* The forecast now supplies just the box and optimality estimate used by its callers. The inertia argument reuses the one-step cyclotomic lift from the prime-density proof. The contributor reported focused Lean checks through `Fired` and `Backpost.Fulfill`, builds of `Scouts`, `Swoop` and `ChebotProof`, and two axiom checks. The merged import graph contains one fewer module and 61 fewer lines.
* [The build at fd534782](https://github.com/1337isnot1337/bsd-further/actions/runs/50598656643) compiled the proof. A local check matched the source and object hashes for all 13,980 reachable modules and ran `checks/Proof.lean` against those objects. The theorem gave the stated equality with only `propext`, `Classical.choice` and `Quot.sound`. This check covers fd534782. Later revisions still need a joint build and the independent comparator check.
* Using the sector price bounds directly removed five modules and 937 lines. The focused Lean build covered 19 modules through Wire.Conclusion and PanelProof. TeranUpchurch removed unused slope lemmas in [PR #52](https://github.com/1337isnot1337/bsd-further/pull/52) and used GradeAPI directly in [PR #53](https://github.com/1337isnot1337/bsd-further/pull/53). The contributor reported focused Lean builds. The combined import check counted 2,023 fewer lines across the three changes.
* At d4f25ce4 the affine bounds come from integrating the radial Bose density in three dimensions. This removes the separate piecewise linear construction and saves 644 lines across the proof. The focused Lean build reached Wire.Conclusion. It used the earlier ScoreSector dependency. The combined source passed the import check.
* The region and pencil arguments now require 58 and 19 laws respectively. Lean checked the two smaller interfaces, their implementations and the direct callers. The region proof used only the three permitted axioms. The local matrix proofs also passed Lean through Vessel.Carry. TeranUpchurch removed 63 unused theorems in [PR #55](https://github.com/1337isnot1337/bsd-further/pull/55) and reported focused builds of the affected modules and their immediate callers. The combined import check counted 877 fewer lines.
* Reweighting the Rayleigh variable in the Gaussian mixture gives the transverse moment bound directly. This removed two modules and 281 lines. The eight-module Lean check reached Wire.Conclusion. In [PR #56](https://github.com/1337isnot1337/bsd-further/pull/56), TeranUpchurch removed three unused modules and moved the remaining layered equality argument into BlockAlgebra. The contributor reported focused builds and an axiom check on BlockSystem.pair_eq. The combined import check counted six fewer modules and 486 fewer lines.
* At 716b6a45 the lower bound gets nonvanishing from the collision estimate. The upper bound now tests positive ranks only. Both use the same modular form and local polynomials. This removes 23 modules and 1,694 lines. With cached dependencies, Lean checked the changed modules through weakBSD, the explicit conclusion in checks/Proof.lean and the deduction from the three inputs. All 11 axiom reports contained only propext, Classical.choice and Quot.sound. These checks used the patch on 9c5d3743. On the merged source, the import check passed and the wiring check compared 253 declarations. A clean joint build remains open.
* The division tower uses the x and z sections to form a pencil. Its callers never use the y section or its equation, so the construction now supplies just x and z. Lean checked the 42 tower modules and 32 direct callers of the changed files. The height and transverse arguments also drop unused constructions for ultraproduct costs, extension of embeddings and decoding. Lean checked 31 modules across those two changes. These were focused builds with cached imports. The combined import check counted three fewer modules and 730 fewer lines.
* At 8608f1c1 the modularity proof applies the holomorphicity and dihedral theta theorems directly. The restriction proof cancels a common nonzero multiplier and handles zero separately. We also removed unused lens products and transport laws and applied Mathlib’s convergence theorem to the tail of the block averages. Focused Lean checks with cached imports covered the modularity theorem, restriction service, packet construction, lens users and block averages. The import check found all tracked modules reachable.
* At d9cd7611 the two rank proofs use the same uniform estimate for the prime kernel. Using cached imports, Lean rebuilt 44 modules and then 17 in a follow-up run. Both runs reached the weak BSD theorem and checked its statement and three permitted axioms. Both assembly comparisons passed for all 80 declarations, first with abstract signatures and then with the imported providers. A joint build is still pending.
* Through 27515f86, Lean checked 62 clients of the degree calculation, 17 modules through the modularity proof, ten modules using the ultrametric bound and seven through the tagged row sum. The two Hecke identities now use the same tuple of eigenvalues. The Gibbs calculation averages over the rows directly. The phase and geometric test checks also reported only the three permitted axioms. These were focused runs with cached imports.
* Through 88cca034, the lane construction passed 15 focused Lean checks and the flag changes passed six. The rank argument now uses a single phase and jitter. The splitting proof takes its four inputs directly, removing eight modules. Both assembly checks compared 80 expanded declarations. Lean rebuilt the assembly and the weak BSD theorem with cached dependencies for that change, then checked the statement and reported only `propext`, `Classical.choice` and `Quot.sound`. The changes still need a joint build.
* Through f0c23446, Lean checked the new Wick expansion and three downstream modules. The crossing identity uses only the three permitted axioms. The flag integral, integral box, radial restriction and pencil kernel changes passed focused checks. The last of these reached the Join assembly. Both palette descent modules passed with the two old nearest point modules excluded.
* The 59 local checks for [#60](https://github.com/1337isnot1337/bsd-further/pull/60) passed. The first 16 ran with the deleted modules still in the cache. No source in that run imported them directly. For [#61](https://github.com/1337isnot1337/bsd-further/pull/61) and [#62](https://github.com/1337isnot1337/bsd-further/pull/62) I checked the changed modules and callers locally. For [#63](https://github.com/1337isnot1337/bsd-further/pull/63) and [#64](https://github.com/1337isnot1337/bsd-further/pull/64) I reviewed the removals against the proof dependencies and the contributors’ build reports. A joint build of these changes is still pending.
* Through 06acbb3d, the reachability check counted 18 fewer modules and 2,481 fewer lines than 7e63da97. This includes #67, #68 and #70. Focused Lean checks covered the volume law, rank signs and their tour caller, stack prices, wire comparisons, maximal bids and ticket exposure. The induction on positive dimensions and the upper endpoint bound each reached the Join assembly with cached dependencies. The [scale change](https://github.com/1337isnot1337/bsd-further/actions/runs/50608685337) passed a 1,468-module check. That run left 99 downstream modules unchecked. The [tropical parsers](https://github.com/1337isnot1337/bsd-further/actions/runs/50610583134) passed a check through their immediate importers. A joint build remains open.
* Through 31824f9a, the import check found one fewer module and 709 fewer lines. In [#71](https://github.com/1337isnot1337/bsd-further/pull/71), the contributor reported two Lean passes for each of the 91 edited modules. The combined principal minor proof and its four clients passed locally. Lean reported only the three allowed axioms for the Laurent crossing identity. Focused checks also passed for the clamped degree formula, Hessian, parity, the four surviving rank route modules and both local factorization modules.
* Through 7bd416b7, [#74](https://github.com/1337isnot1337/bsd-further/pull/74) removed 51 declarations. I found no uses outside the deleted proofs in the compiled reference graph. The contributor reported rebuilding 81 modules. Both weight raising arguments keep the seed level because the later bounds only constrain primes other than 3. Lean checked the changed modules and selected callers, including both weight raising paths, the determinant calculation and the prime selection argument.
* The capacity and binary matching changes passed focused Lean builds and a combined replay of the final theorem with cached dependencies. The comparison checked 80 expanded declarations against the adapted upstream statements and proof terms. The theorem used only `propext`, `Classical.choice` and `Quot.sound`. A joint rebuild and independent comparison of this revision are still pending.
* At f8dfba00, the real rank estimate tests the Gram inequality on preimages of an orthonormal basis of the column space. Seven modules and two axiom probes passed. The five-by-five determinant proof keeps its integer multiplier in the quotient and cancels it only after acting on the vector. Lean checked that proof and its use in the frame argument. For [#75](https://github.com/1337isnot1337/bsd-further/pull/75), the contributor reported compiling all 23 changed modules. I checked the declaration headers and reviewed the proof changes, including proofs inside definitions. The import count includes all three changes.

## Reproduction

Run these from the checkout with its pinned toolchain. The first command needs only Lean. The focused checks need Mathlib. The wiring check expects the original OpenAI Lean directory in the environment variable `UPSTREAM_LEAN`.

```sh
lean --run checks/Closure.lean
lake exe cache get
scripts/check-endpoint.sh
lake build OAI.NumberTheory.BSD.RADCOM.ST.ChebotProof
lake env lean checks/Density.lean
lake build OAI.NumberTheory.RankCircuits.LT.Outer.Center OAI.NumberTheory.BSD.RADCOM.ST.Rankin.Atlas
lake env lean checks/Rankin.lean
lake build OAI.NumberTheory.RankCircuits.Analytic.HW
lake env lean checks/RankBound.lean
lake build OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice
lake env lean checks/Rates.lean
lake build OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
lake env lean -DautoImplicit=false checks/Line.lean
lake build OAI.NumberTheory.HeckeWeil.Flats.Induction
lake env lean -DautoImplicit=false checks/Assembly.lean
lake build OAI.NumberTheory.RankCircuits.XL.EC.Lamp OAI.NumberTheory.RankCircuits.XL.EC.Cusp OAI.NumberTheory.RankCircuits.XL.EC.Shoal
lake env lean -DautoImplicit=false checks/Arithmetic.lean
lake env lean -DautoImplicit=false checks/Identities.lean
lake env tools/check_join.sh "$UPSTREAM_LEAN" --wiring
```

The full replay requires the complete graph. The comparator also needs the upstream comparator tools installed.

```sh
lake build OAI.NumberTheory.BSD.WeakBSD
lake env lean checks/Proof.lean
lake env tools/check_join.sh "$UPSTREAM_LEAN"
lake env comparator ComparatorChallenges/BSD.json
```
