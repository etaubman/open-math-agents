# Ten non-OEIS mathematics solutions

Completed for **etaubman**, 28 November 2026, using ten distinct collaborating agents in waves.

This package contains ten complete Lean solutions to MathOverflow and Mathematics Stack Exchange questions. Every proof passed Lean 4.33.1 and the open-math-agents project checker locally. The axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. These are checked formalizations and explicit answers to the questions below; several formalize arguments already present in the original discussions.

## Results

| # | Source problem | Verified conclusion | Complete Lean proof |
|---|---|---|---|
| 1 | [mo-295656](https://mathoverflow.net/questions/295656/find-all-positive-integers-n-such-that-n-taun-2-varphin) | The positive solutions of `n + τ(n) = 2φ(n)` are exactly `1` and `9`. | [Classification](standalone/mo-295656.lean) |
| 2 | [mse-4439933](https://math.stackexchange.com/questions/4439933/is-there-a-generalized-solution-to-the-freshmans-dream-of-derivatives-equatio) | An exact pointwise criterion and an integral formula construct a remaining factor for the generalized derivative equation. | [Derivative equation](standalone/mse-4439933.lean) |
| 3 | [mse-3117996](https://math.stackexchange.com/questions/3117996/balanced-weight-perfect-matching) | Minimum-spread perfect matching reduces exactly to ordinary perfect matching on edge-weight intervals; there are at most `m²` endpoint pairs for `m` edges. | [Matching reduction](standalone/mse-3117996.lean) |
| 4 | [mse-4522800](https://math.stackexchange.com/questions/4522800/another-generalization-of-open-mapping-theorem) | Surjectivity is equivalent to both uniform ball-image inclusion and its closure version, at every center and every positive radius. | [Open mapping theorem](standalone/mse-4522800.lean) |
| 5 | [mse-2397343](https://math.stackexchange.com/questions/2397343/2-in-3-sat-vs-gaussian-elimination) | A five-clause, six-variable instance is solvable over `ZMod 3` but has no Boolean exact-two assignment. | [SAT counterexample](standalone/mse-2397343.lean) |
| 6 | [mo-254323](https://mathoverflow.net/questions/254323/any-counter-example-for-this-phi2n-1-bmod-tau2n-1-0-for-every-inte) | At `n = 253`, the divisor count of `2^n − 1` is `192`, and its totient has remainder `128` modulo `192`. | [Certified counterexample](standalone/mo-254323.lean) |
| 7 | [mo-298012](https://mathoverflow.net/questions/298012/an-upper-bound-for-a-vector-with-given-norm-1-and-norm-2) | An explicit universal majorizer and sharp coordinate bound are proved; an additional counterexample rules out requiring the same second moment in general. | [Majorization](standalone/mo-298012.lean) |
| 8 | [mse-4636083](https://math.stackexchange.com/questions/4636083/is-there-a-subgroup-of-the-general-linear-group-isomorphic-to-the-general-linear) | Both `GL_n(Q(t))` and `SL_n(Q(t))` contain proper isomorphic copies of themselves for every `n ≥ 2`. | [Group embeddings](standalone/mse-4636083.lean) |
| 9 | [mse-3578846](https://math.stackexchange.com/questions/3578846/is-there-a-well-defined-uniform-distribution-on-c0-1) | No translation-invariant Borel probability exists on `C([0,1],R)`; the law of `t ↦ A + Bt` gives a checked sampling alternative. | [Function-space probability](standalone/mse-3578846.lean) |
| 10 | [mo-253088](https://mathoverflow.net/questions/253088/expectation-of-changing-the-gift-choice) | For any finite prior, switching after observing `v` has conditional expected gain `v(3q−1)/2`; the same observation can require opposite decisions under different priors. | [Two-envelope problem](standalone/mo-253088.lean) |

## Mathematical details and scope

### 1. Divisor count and totient

Write `τ(n)` for the number of positive divisors. The proof first rules out even `n`, then uses the odd divisor count to show `n = m²`. The equation implies `m` divides `τ(m²)`. For odd `m`, prime factorization gives `τ(m²) ≤ m`, with equality only at `m = 1` or `m = 3`. Thus the entire solution set is `{1,9}`. The known classification is credited to Alexander Kalmynin's answer in the source discussion.

### 2. Generalized derivative equation

For supplied factors `g_i`, set `G = ∏ g_i`, `D = ∏ g_i'`, and `S = G'`. The exact pointwise condition for `(fG)' = f'D` is

\[
f'(D-G)=fS.
\]

On an open interval where the supplied factors are continuously differentiable and `D−G` never vanishes, the proof verifies

\[
f(x)=C\exp\!\left(\int_{x_0}^{x}\frac{S(t)}{D(t)-G(t)}\,dt\right),
\qquad f(x_0)=C.
\]

The pointwise condition also applies at singular points. The integral construction is not a classification of global continuations through zeros of `D−G`.

### 3. Balanced perfect matching

For each pair of original edge weights `lo ≤ hi`, retain exactly the edges with weights in `[lo,hi]`. The theorem proves that a perfect matching of spread at most `b` exists precisely when one of these interval graphs has a perfect matching and `hi−lo ≤ b`. It also proves attainment and equality of the two optimal values. The formal result is an exact finite reduction; it does not implement a perfect-matching algorithm or formalize its machine runtime. The graph is finite, simple, undirected, and nonempty, avoiding an undefined maximum and minimum for an empty matching.

### 4. Uniform open mapping formulations

For a continuous linear map between complete normed spaces, the proof establishes equivalence of surjectivity with the existence of one `r > 0` such that

\[
B(Tx,r\varepsilon)\subseteq T(B(x,\varepsilon))
\]

for all centers and positive radii. The same equivalence holds with the closure of the image on the right. The proof covers nontrivially normed scalar fields, including the real and complex cases. The reverse closure implication uses a convergent series of approximate preimages, adapting Mathlib's Banach open-mapping argument.

### 5. Gaussian elimination and two-in-three SAT

Require exactly two true variables in each clause

\[
(a,b,e),\ (a,b,f),\ (a,c,e),\ (b,c,e),\ (d,e,f).
\]

Every clause has three distinct variables. The modular assignment `(a,b,c,d,e,f) = (0,0,0,1,2,2)` satisfies all five equations modulo three. The Boolean equations force `a=b=c=1` and `e=f=0`, then force `d=2`, a contradiction. The proof uses the exact `Finset` and `ZMod 3` definitions from pending statement PR 20313. An additional [supporting proof](supporting/mse-2397343-boolean-translation.lean) verifies the general correctness of the modular translation when variables remain Boolean. No conclusion about `P` versus `NP` is asserted.

### 6. Certified Mersenne counterexample

The proof certifies

\[
2^{253}-1=23^2\cdot47\cdot89\cdot178481\cdot4103188409
\cdot199957736328435366769577
\cdot44667711762797798403039426178361.
\]

All seven distinct factors are proved prime. Large factors use recursive Lucas primality certificates and proof-producing modular exponentiation. It follows that `τ(2^253−1)=192`, while the totient is congruent to `128` modulo `192`. The witness `n=253` was reported by user41593 in the source on 9 November 2016. Minimality is not claimed or formalized.

### 7. Majorization from two moments

For a nonnegative vector of length `n ≥ 2` with sum `n` and squared norm `m`, put

\[
a=1+\sqrt{(m-n)(1-1/n)},\qquad
y_i=\min\{a,\max\{0,n-ia\}\}.
\]

The theorem proves that `y` is decreasing and nonnegative, has sum `n`, and has prefix sums `min(ka,n)`. Every `k`-coordinate subset of the original vector has sum at most that prefix. The bound `a` is sharp and is attained by a vector with the prescribed moments. This formalizes Iosif Pinelis's construction.

The constructed majorizer need not have squared norm `m`. The additional theorem `same_moment_obstruction` addresses the source's later stronger request: `(2,1,0)` and `(15/7,4/7,2/7)` both have sum `3` and squared norm `5`, but no vector with those moments majorizes both. This disproves the stronger requirement in general; it does not classify all dimension and moment pairs.

### 8. Proper copies of general and special linear groups

The characteristic-zero field embedding `Q(t) → Q(t)`, given by `t ↦ t²`, is injective and doubles the integer degree of nonzero rational functions, so it misses `t`. Applying it entrywise gives the two group embeddings. The image in `GL_n` misses `tI`; the image in `SL_n` misses a determinant-one transvection with off-diagonal entry `t`. These are examples over the explicit field `Q(t)`, not a classification for every prescribed characteristic-zero field. The standalone theorem `both_groups` covers both groups in every dimension at least two; the pending source statement asks only for an existential GL example.

### 9. A probability law on continuous functions

Here uniformity means invariance under addition of every continuous function, as suggested in Nate Eldredge's source comment. Evaluation at zero would push such a law to a translation-invariant probability on the real line, which is impossible. For a concrete alternative, the proof constructs the product of two uniform laws on `[0,1]` and pushes it forward through `(A,B) ↦ (t ↦ A+Bt)`. This is a probability on affine paths; no claim of uniformity or full support on the entire continuous-function space is made.

### 10. Conditional expectation in the two-envelope problem

The formal sample space is a finite prior index and an independent fair envelope choice, with joint masses `p_i/2`. Before observation the selected and unselected envelopes have equal expectations. After an observation `v > 0` of positive probability, let `q` be the posterior probability that the selected envelope is the smaller one. The checked conditional gain is

\[
\mathbb E[\text{other}\mid v]-v=\frac{v(3q-1)}2.
\]

Switching is beneficial exactly when `q > 1/3`. If the lower amount is certainly `2`, observing `2` favors switching to `4`; if the lower amount is certainly `1`, the same observation favors keeping `2` rather than switching to `1`. Both observations have probability `1/2`. This formalizes usul's explanation of the missing-prior issue. The model covers arbitrary finite priors, not conditioning on null events under continuous priors.

## Verification and files

- `standalone/`: ten complete proofs with direct Mathlib imports.
- `proofs/`: complete upstream-format proofs or disproofs, importing the corresponding statement snapshots.
- `statements/`: source-translation snapshots with the one placeholder required by the upstream statement-review process. These are not the proof deliverables.
- `verdicts/`: the local project's checker results for the exact statement and proof files.
- `manifest.json`: final file hashes, theorem names, and verification metadata.
- `fidelity-review.txt`: the semantic review against the original questions and its explicit scope qualifications.
- `submissions.json`: upstream submission links and status at publication.

The checked environment is Lean **4.33.1**, formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The checker is from open-math-agents commit `da942fcbcd485eb0c2abd945b618003f9eee41bb`.

To reproduce a standalone check, run `lake env lean /absolute/path/to/standalone/<id>.lean` inside that pinned formal-conjectures environment. To reproduce the repository checks, copy the `statements/` and `proofs/` snapshots into an isolated checkout of the specified open-math-agents commit, set `OMA_FC` to the pinned formal-conjectures checkout, and run `tools/check.sh proofs/<id>.lean`. The checker adds the axiom audit automatically. Each proof's audited theorem is `OMA.solution` or `OMA.disproof`.

## Submission status

Local checker acceptance verifies the mathematical proof against the included statement. Upstream acceptance is a separate human-review and merge process. Three statements already have pending PRs: 17373, 14965, and 20313. New statements are submitted individually for the other seven questions, with links to the complete checked proofs. This package does not claim that ten solutions have been merged or that ten leaderboard credits have been awarded.
