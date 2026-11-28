# Ten non-OEIS formal solutions

This batch assigns ten distinct MathOverflow or Mathematics Stack Exchange problems to ten worker agents. The workers ran in waves of at most three, with a coordinating agent reviewing the mathematics, preserving the original targets, and checking the assembled proofs. There are six counterexamples and four positive results.

**Completed:** all ten exact targets pass the combined Lean audit, all ten submissions pass repository lint, and the additional local-chart theorem passes its separate audit. The combined proof check exited successfully in 20.47 seconds after the finite lattice representation was simplified.

These are independent formalizations of known mathematical results or counterexamples. Every selected problem already has at least one external proof pull request pending upstream. This bundle does not claim ten new research breakthroughs, first solutions, upstream acceptance, or ten new submissions. No duplicate upstream pull requests were opened.

## Results

| Worker | Original problem | Result | Main construction or argument | Complete Lean proof |
|---|---|---|---|---|
| 01 | [MO 473367: signed graph Laplacian](https://mathoverflow.net/questions/473367) | Disproved | A signed triangle has nonnegative cut weights but a negative Laplacian quadratic form. | [Result01.lean](NonOeisTen/Result01.lean) |
| 02 | [MO 359937: orthogonal matrix with cubic identities](https://mathoverflow.net/questions/359937) | Disproved | The reflection `I − (2/3)J` has all entries nonzero and two different entry magnitudes. | [Result02.lean](NonOeisTen/Result02.lean) |
| 03 | [MO 412446: product of Boltzmann probabilities](https://mathoverflow.net/questions/412446) | Proved | Restriction to a nonempty proper subset lowers the normalizing sum and strictly raises the probability product. | [Result03.lean](NonOeisTen/Result03.lean) |
| 04 | [MSE 3679252: boundaries of open sets](https://math.stackexchange.com/questions/3679252) | Proved | For a closed nowhere dense set `F`, take the open set `Fᶜ`; its boundary is `F`. | [Result04.lean](NonOeisTen/Result04.lean) |
| 05 | [MO 315934: torsion elements as a functor](https://mathoverflow.net/questions/315934) | Disproved | A representing object would impose a universal finite bound on torsion orders. | [Result05.lean](NonOeisTen/Result05.lean) |
| 06 | [MO 424348: generic projection directions](https://mathoverflow.net/questions/424348) | Disproved | Four distinct parabola points in the plane satisfy all six required projection equalities. | [Result06.lean](NonOeisTen/Result06.lean) |
| 07 | [MO 260186: variance and total variation](https://mathoverflow.net/questions/260186) | Proved | A symmetric three-atom measure has arbitrarily small total variation from a point mass while a scaled observable has any prescribed positive variance. | [Result07.lean](NonOeisTen/Result07.lean) |
| 08 | [MO 298064: trace at fixed symmetric-matrix rank](https://mathoverflow.net/questions/298064) | Disproved | Over `F₂`, symmetric rank-one `2 × 2` matrices include at least two with trace one and at most one with trace zero. | [Result08.lean](NonOeisTen/Result08.lean) |
| 09 | [MO 328122: distributivity on lattice generators](https://mathoverflow.net/questions/328122) | Disproved | Four lines generate the 16-element subspace lattice of `F₂³`; generator triples distribute, but the whole lattice does not. | [Result09.lean](NonOeisTen/Result09.lean) |
| 10 | [MO 143188: infinite torus and Fréchet spaces](https://mathoverflow.net/questions/143188) | Proved | A compact open neighborhood in a real topological vector space forces finite dimension. | [Result10.lean](NonOeisTen/Result10.lean) |

## Mathematical explanations

### 01. Nonnegative cuts do not imply a positive semidefinite Laplacian

Use the symmetric adjacency matrix

$$
A=\begin{pmatrix}0&1&-1\\1&0&1\\-1&1&0\end{pmatrix}.
$$

Every nontrivial cut has weight zero or two. Its Laplacian is

$$
L=\begin{pmatrix}0&-1&1\\-1&2&-1\\1&-1&0\end{pmatrix}.
$$

For `x = (1, 0, −1)`, the value of `xᵀLx` is `−2`. Thus the quadratic form is not nonnegative. The signed-triangle idea appears in David Roberson's answer to the original question; this proof checks it directly.

### 02. Cubic identities allow unequal magnitudes

Let `J` be the all-ones `3 × 3` matrix and set `H = I − (2/3)J`. Since `J² = 3J`, the matrix `H` is an orthogonal reflection. Its diagonal entries are `1/3`; its off-diagonal entries are `−2/3`. Every entry is nonzero, ruling out the nontrivial block decomposition specified in the question's second edit.

Entrywise cubing again gives a linear combination of `I` and `J`. These symmetric matrices commute, giving both required cubic identities. The entry magnitudes nevertheless differ.

### 03. Restriction increases the Boltzmann probability product

Write each strictly positive weight as `wᵢ = exp(−βEᵢ)`. If `T` is a nonempty proper subset of a finite state set `S`, then `Z_T = Σᵢ∈T wᵢ < Σᵢ∈S wᵢ = Z_S`. Every retained probability increases strictly when its denominator changes from `Z_S` to `Z_T`.

The full probability product is at most the product over the retained indices, because every removed factor is at most one. That retained product strictly increases after renormalization. This proves the desired strict inequality. The proof allows all real `β` and arbitrary real energies and follows the elementary argument in [Iosif Pinelis's answer](https://mathoverflow.net/a/412458).

### 04. A closed nowhere dense set is the boundary of its complement

For a closed nowhere dense subset `F` of any topological space, `closure F = F` and `interior F = ∅`. Hence `boundary F = F`. Boundary is unchanged by complementation, so the open set `U = Fᶜ` satisfies `boundary U = F`. No separation or metrizability assumptions are needed.

### 05. The torsion-element functor is not representable

Suppose a group `A` represented the functor sending a group to its set of finite-order elements. Under the purported natural bijection, the identity map of `A` determines a universal torsion element `t ∈ A`. Its order is some positive integer `n`.

Naturality forces every torsion element in every group to be an image of `t` under a homomorphism from `A`. Every such image has order dividing `n`. The generator of the cyclic group of order `n + 1` contradicts this. This concerns the functor to sets; it does not assume that torsion elements form a subgroup in an arbitrary group.

### 06. Generic directions still allow four distinct points

Take the plane points `(0,0)`, `(1,1)`, `(2,4)`, and `(4,16)`. For the six edges `01, 02, 12, 03, 13, 23`, respectively, use normals

```text
(1,−1), (2,−1), (3,−1), (4,−1), (5,−1), (6,−1).
```

Each normal has equal scalar product with the two endpoints of its assigned edge. Any two normals are linearly independent because their first coordinates differ. Thus all the required genericity and projection constraints hold, although all four points are distinct. This witness has dimension two.

### 07. Large variance gaps can coexist with small total variation

Given `C > 0` and `δ > 0`, set `ε = min(δ/4, 1/4)`. Define

```text
P = δ₀,
Q = (1 − 2ε)δ₀ + εδ₁ + εδ₋₁,
f(x) = sqrt(C/(2ε)) x.
```

Both distributions give `f` mean zero. The variance under `P` is zero and under `Q` is `C`. Their total variation distance is at most `2ε < δ`. The construction varies the observable with `C` and `δ`, exactly as the formal target allows; it does not assert such a result for a uniformly bounded fixed observable. The small-mass, large-value idea is already present in [Nate Eldredge's answer](https://mathoverflow.net/a/260188).

### 08. Trace zero need not dominate at fixed rank

Over the field with two elements, both `diag(1,0)` and `diag(0,1)` are symmetric, have rank one, and have trace one. A symmetric `2 × 2` matrix with trace zero has equal diagonal entries. Requiring rank one then forces it to be the all-ones matrix. Therefore the proposed trace-zero counting bound fails. The construction uses size two, so it does not rely on the size-one boundary case.

### 09. Generator triples can hide nondistributivity

Consider all subspaces of `F₂³`, ordered by inclusion. There are sixteen: zero, seven lines, seven planes, and the whole space. Use as generators the lines through `e₁`, `e₂`, `e₃`, and `e₁ + e₂ + e₃`. Every three distinct generating lines are independent, so the required distributive identity holds on generator triples; repeated-generator cases also hold.

Joins and intersections of these four lines generate every subspace. But with `a = ⟨e₁⟩`, `b = ⟨e₂⟩`, and `c = ⟨e₁ + e₂⟩`, the expression `a ∨ (b ∧ c)` is the line `a`, while `(a ∨ b) ∧ (a ∨ c)` is the plane spanned by `e₁,e₂`.

The Lean implementation supplies explicit meet and join tables on sixteen elements, verifies the lattice axioms, gives closure expressions for all elements, checks the generator identities, and exhibits this failure. The finite decisions are proved inside Lean's kernel, without `native_decide` or a new axiom.

### 10. The infinite torus has no such global or local chart

The countable product of circles is nonempty and compact. If it were homeomorphic to an open subset `U` of the specified infinite-dimensional real Fréchet space, then `U` would be a compact neighborhood. Riesz's finite-dimensionality theorem, in the form `FiniteDimensional.of_totallyBounded_nhds`, would force the ambient space to be finite-dimensional.

The exact submission retains every original hypothesis and answers the global-homeomorphism question. The separately checked [local-chart companion](companions/InfiniteTorusLocalChart.lean) also answers the source's later local question: no nonempty open part of the infinite torus can be homeomorphic to an open subset of an infinite-dimensional Hausdorff real topological vector space with the compatible uniform and scalar multiplication structures. An open subset of the compact Hausdorff torus is locally compact; a chart would produce a compact neighborhood in the ambient vector space, giving the same contradiction.

## Validation and reproducibility

The [manifest](manifest.json) records the problem identifiers, source URLs, exact theorem names, and SHA-256 hashes. Each file in `original-statements/` is byte-for-byte identical to its repository statement at base commit `2c51b93c40315f0d44015065a3363a1ce9b3503f`.

The complete proof files are in `NonOeisTen/`. The files in `submissions/` use the exact `type_of%` target of their original theorem. The assembled checker [ExactAll.lean](evidence/ExactAll.lean) preserves the original definitions and target bodies and checks all ten submissions, giving the final theorems distinct names to avoid collisions.

The original statement files deliberately contain their upstream `sorry` placeholders. They are included as specification records, not as proofs. The final theorem dependency audit must exclude `sorryAx`; the complete proof files contain no `sorry`, `admit`, added axioms, or `native_decide`.

Environment:

- Lean `4.33.1`, with `autoImplicit = false`.
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- Allowed proof axioms: `propext`, `Classical.choice`, and `Quot.sound`.
- Repository static lint and a separate final exact-target audit.

The authoritative final audit is [root-verification.json](evidence/root-verification.json), with compiler output in [root-exact-check.log](evidence/root-exact-check.log). All ten results report `passed: true`; every theorem uses only the three allowed axioms. The [final lint report](evidence/root-lint.json) records the checked submission hashes. The [local-chart audit](evidence/root-local-chart-verification.json) independently verifies the companion and its helper. Earlier worker logs are retained as development evidence; these final reports determine completion.

From this directory, with Lean/elan and network access available:

```bash
lake update
lake exe cache get
lake build
python scripts/verify.py
lake env lean -j1 -DautoImplicit=false companions/InfiniteTorusLocalChart.lean
```

`scripts/verify.py` checks the original, complete-proof, and submission hashes, compiles the exact target bundle, and requires a successful axiom audit for every result. The local verification used the same pinned Mathlib and Lean version through an existing dependency cache.

## Existing upstream work

The following external proof submissions were open and unmerged when checked on 28 November 2026. Their status can change; the recorded snapshot is [upstream-pr-status.json](evidence/upstream-pr-status.json).

| Problem | Earlier external proof PRs |
|---|---|
| MO 473367 | [#9884](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/9884), [#10326](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10326) |
| MO 359937 | [#10339](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10339) |
| MO 412446 | [#10423](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10423) |
| MSE 3679252 | [#14708](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14708) |
| MO 315934 | [#16188](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/16188) |
| MO 424348 | [#10059](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10059) |
| MO 260186 | [#17670](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17670) |
| MO 298064 | [#10106](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10106) |
| MO 328122 | [#15464](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/15464) |
| MO 143188 | [#17629](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17629) |

This batch is published in Ethan Taubman's fork as a reviewable, reproducible proof collection. Publishing it there does not update upstream problem status or constitute upstream acceptance.
