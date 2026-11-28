# Ten verified non-OEIS solutions — 28 November 2026

Ten subagents worked in rolling batches of at most three. All ten selected problems are MathOverflow items, distinct from the previous 417-item exclusion list. The batch contains **six proofs and four counterexamples**, each accepted by the Lean kernel against the exact submitted statement.

These are formal solutions and explicit constructions, including known results already given in source comments. They are not presented as ten newly solved open research problems.

## Results

| Agent | Problem | Result | Complete proof | Statement review |
|---|---|---|---|---|
| solver_01 | [mo-111771](https://mathoverflow.net/questions/111771/automorphisms-of-a-finite-group-stabilizing-a-subgroup) — Subgroup-stabilizer index bound | proof | [Lean](proofs/mo-111771.lean) | [PR #20863](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20863) |
| solver_02 | [mo-478522](https://mathoverflow.net/questions/478522/proving-this-function-is-convex) — Matrix-weighted entropy convexity | disproof | [Lean](proofs/mo-478522.lean) | [PR #21092](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21092) |
| solver_03 | [mo-419363](https://mathoverflow.net/questions/419363/banach-algebras-for-which-left-invertible-implies-invertible) — Noncommutative directly finite Banach algebra | proof | [Lean](proofs/mo-419363.lean) | [PR #20869](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20869) |
| solver_04 | [mo-483654](https://mathoverflow.net/questions/483654) — Cubic nonnegative-matrix inequality | proof | [Lean](proofs/mo-483654.lean) | [PR #21162](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21162) |
| solver_05 | [mo-444295](https://mathoverflow.net/questions/444295/maximal-minors-of-tensor-product) — Maximal minors of a tensor square | disproof | [Lean](proofs/mo-444295.lean) | [PR #21166](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21166) |
| solver_06 | [mo-345716](https://mathoverflow.net/questions/345716/can-a-quadratic-polynomial-in-mathbbf-px-1-dots-x-d-divide-a-linea?r=31) — Finite-field quadratic zero loci | proof | [Lean](proofs/mo-345716.lean) | [PR #21333](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21333) |
| solver_07 | [mo-95937](https://mathoverflow.net/questions/95937/copositive-matrix) — Copositivity criterion | proof | [Lean](proofs/mo-95937.lean) | [PR #21335](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21335) |
| solver_08 | [mo-397958](https://mathoverflow.net/questions/397958/structure-of-certain-arithmetic-sets) — Arithmetic sets and endpoint progressions | disproof | [Lean](proofs/mo-397958.lean) | [PR #21337](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21337) |
| solver_09 | [mo-336099](https://mathoverflow.net/questions/336099/hadamard-ell-p-sum-of-two-symmetric-positive-semidefinite-matrices-follow-up) — Entrywise Euclidean sums of correlation matrices | disproof | [Lean](proofs/mo-336099.lean) | [PR #21342](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21342) |
| solver_10 | [mo-254890](https://mathoverflow.net/questions/254890/is-the-following-inequality-true-for-the-norm-of-moore-penrose-pseudoinverses) — Moore-Penrose inverse operator-norm bound | proof | [Lean](proofs/mo-254890.lean) | [PR #21346](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21346) |

## Mathematical content

### 1. Automorphisms preserving a subgroup — mo-111771

If a finite group G has order kl and H has order k, then the subgroup A_H of automorphisms preserving H satisfies

$$
[\operatorname{Aut}(G):A_H]\leq\binom{kl}{k}.
$$

Orbit–stabilizer identifies this index with the number of automorphic images of H. Each is a k-element subset of G, giving the bound. The main formal statement supplies this explicit bound as a witness to the source's request for a bound depending only on k and l; the helper covers all subgroups.

**Scope:** Will Sawin already stated this elementary bound in the source discussion. The author wanted a better-growing estimate, and the same discussion gives a stronger generator bound. This result formalizes the elementary estimate; it neither improves it nor claims optimality.

### 2. Matrix-weighted entropy is not always convex — mo-478522

For the source function f(x)=Σᵢxᵢ log(ΣⱼCᵢⱼxⱼ), take

$$
C=\begin{pmatrix}1&18/25&3/8\\18/25&1&9/10\\3/8&9/10&1\end{pmatrix},
\quad x_0=(1/100,3/50,93/100),\quad v=(-3,8,-5).
$$

The matrix is symmetric positive definite, its entries lie in [0,1], and its diagonal is 1. An exact LDL certificate has positive pivots 1, 301/625 and 97/2752. The line x₀+tv stays in the positive simplex for |t|<1/1000. Along this line the second derivative at zero is

$$
-\frac{1270918530986347784800}{763701012877976381043}<0.
$$

The proof derives this value using product and logarithm differentiation, and contradicts the monotonicity of a convex function's derivative. Thus the full universal convexity conjecture is false. The source comments already discuss possible nonconvexity; no priority claim is made.

### 3. A noncommutative directly finite Banach algebra — mo-419363

Take the complex algebra M₂(C), with its induced operator norm. Finite dimensionality gives completeness. The matrix units E₀₁ and E₁₀ do not commute. For square matrices over a field, ba=I implies ab=I, so every left-invertible element is invertible. This witnesses the complete existential question. Matrix algebras were already suggested by Tomasz Kania in the source comments; Benjamin Steinberg supplied the directly-finite terminology.

### 4. The cubic inequality for a nonnegative matrix — mo-483654

For every entrywise nonnegative real n×n matrix A,

$$
(\mathbf1^T A\mathbf1)^3\leq n^2\mathbf1^T A^TAA^T\mathbf1.
$$

Let rᵢ and cⱼ be the row and column sums, S=ΣᵢⱼAᵢⱼ, and T=ΣᵢⱼAᵢⱼrᵢcⱼ. AM–GM gives 3t²≤rc+t³/r+t³/c for positive r,c,t. Multiply by Aᵢⱼ and sum; each normalized row or column contributes at most one. This gives 3t²S≤T+2nt³. Set t=S/n. Zero entries, zero margins, and degenerate cases are handled explicitly, and a separate identity identifies T with the displayed matrix product.

This is known mathematics. The [linked source discussion](https://mathoverflow.net/questions/189222/cauchy-schwarz-proof-of-sidorenko-for-3-edge-path-blakley-roy-inequality) contains fedja's AM–GM proof. Alexander Sidorenko attributes the asymmetric inequality to Atkinson, Watterson and Moran (1960).

### 5. Tensor squares need not preserve small maximal minors — mo-444295

Use the integer matrix

$$
A=\begin{pmatrix}1&0&0&-1&-1&0\\0&1&0&1&0&-1\\0&0&1&0&1&1\end{pmatrix}.
$$

Every 3×3 minor is 0 or ±1. But the nine zero-based columns 2,3,6,11,13,19,24,34,35 of the row-major Kronecker square A⊗A form a 9×9 minor with determinant 2. Lean checks the original minors and a sparse Laplace-expansion certificate for the tensor minor. This uses the full corrected maximal-minor dimensions from the source; the retracted different-size example in the comments is not used.

### 6. A quadratic zero locus can lie in a hyperplane — mo-345716

For any prime p≡3 (mod 4), choose d=2, c=0, M=X₁²+X₂² and L=X₁. If x²+y²=0 and either coordinate is nonzero, then −1 is a square in Fₚ, a contradiction. Hence the quadratic zero locus is exactly the origin and is contained in the zero locus of the nonconstant linear polynomial.

The formal theorem uses actual multivariate polynomials and evaluation, and supplies these examples for arbitrarily large primes. Fixed d=2 and unbounded p realizes the source's informal d≪p regime without inventing a numerical constant. This is an affirmative existence answer, not a claim for every prescribed p,d,c or a classification of all parameter choices.

**Additional direct proof for d≥3 (ordinary mathematical proof, separate from the ten kernel-verified statements):** for odd p, every field element is a sum of two squares, because the square set and its translate each have (p+1)/2 elements. For any coordinate i, choose two other coordinates j,k and u²+v²=c−1. The two sphere points with i-coordinate ±1 and j,k-coordinates u,v force 2aᵢ=0 if an affine linear polynomial vanishes on the sphere. Thus every aᵢ=0, and evaluating at a sphere point forces the constant term to vanish. This answers the source's d≥3 request without a restriction relating d and p. The full supplementary explanation is [here](explanations/mo-345716-higher-dimension.md); no unverified Lean draft is included.

### 7. An exact copositivity criterion — mo-95937

For a real positive semidefinite Q,

$$
\alpha J-Q\text{ is copositive}\iff Q_{ii}\leq\alpha\text{ for every }i.
$$

Necessity follows by testing coordinate vectors. For sufficiency, apply positive semidefiniteness to eᵢ−eⱼ to obtain 2Qᵢⱼ≤Qᵢᵢ+Qⱼⱼ≤2α. Thus αJ−Q is entrywise nonnegative and copositive. The source's entrywise nonnegativity assumption on Q is retained in the main theorem; the helper proves it unnecessary. The classification is credited to alex o.'s 2012 source comments.

### 8. Arithmetic sets need not be unions of endpoint progressions — mo-397958

The set A={−1,−3/4,−1/2,0,1/2,3/4,1} satisfies all endpoint, symmetry, interval and midpoint conditions in the question. Any arithmetic progression contained in [−1,1] and containing both endpoints is of the form {−1+2i/n:0≤i≤n}, with n>0. If it contains 3/4, then 8i=7n, and the valid index j=3i−2n gives the element 1/4. Since 1/4 is absent from A, no such cover exists.

The witness is the N=4 instance of Terry Tao's family in the source comments. **This disproves the explicit proposed characterization; it does not classify all arithmetic sets.**

### 9. Entrywise Euclidean sums can destroy positive semidefiniteness — mo-336099

Let A and B be the correlation matrices with quadratic forms

$$
x^TAx=(x_1+x_2)^2+(x_3+x_4)^2,\qquad
x^TBx=(x_1+x_3)^2+(x_2+x_4)^2.
$$

They have nonnegative entries and diagonal 1. Their entrywise combination Cᵢⱼ=√(Aᵢⱼ²+Bᵢⱼ²) has diagonal √2 and the off-diagonal pattern of a four-cycle. At v=(1,−1,−1,1), vᵀCv=4√2−8<0. Hence C is not positive semidefinite. This is a complete formalization of fedja's source-comment counterexample.

### 10. The Moore–Penrose inverse bound — mo-254890

If L is real symmetric positive semidefinite and ‖I−L‖op<1, then

$$
\|L^+\|_{\mathrm{op}}\leq\frac1{1-\|I-L\|_{\mathrm{op}}}.
$$

The norm condition already makes L invertible by the Neumann-series theorem. For M=L⁺, the first Penrose equation LML=L gives LM=I. Then M=I+(I−L)M, so ‖M‖≤1+‖I−L‖‖M‖; rearrange. The statement uses the Euclidean operator norm and all four Penrose equations, retaining the positive-semidefinite hypothesis. Fedor Petrov explained automatic invertibility in the original comments. The author's final comment acknowledges the correction and does not change the question's norm.

## Verification and review status

Each file in `proofs/` proves the exact type imported from its matching `statements/` file, or its negation for a counterexample. All ten passed the repository's `tools/check.sh`, which performs static linting, compilation against pinned dependencies, and an axiom audit. Individual machine-readable verdicts are in `verification/`; independent standalone logs are in `audits/`. `manifest.json` records file hashes, solver assignments and dependencies.

- Lean: **4.33.1**.
- formal-conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- open-math-agents checker: `da942fcbcd485eb0c2abd945b618003f9eee41bb`.
- Permitted dependencies: `propext`, `Classical.choice`, `Quot.sound` only.
- Complete proofs contain no proof placeholders, added axioms or `native_decide`.

The separate statement files intentionally contain the single `sorry` required by the project's statement-translation workflow. The checked proofs do not depend on `sorryAx`. Submitted statement PRs await human review; the table records submission status. Local kernel acceptance is not an upstream merge, proof credit, or a claim that ten previously unknown research results were discovered.

### Reproduce the exact checks

In an open-math-agents checkout using the checker commit above, copy this batch's `statements/*.lean` and `proofs/*.lean` into the corresponding top-level directories. Set `OMA_FC` to a formal-conjectures checkout at the pinned commit, with its pinned Mathlib cache and Lean toolchain installed. Then run, for each problem:

```sh
bash tools/check.sh proofs/mo-111771.lean verdict-mo-111771.json
```

Repeat with the other nine IDs from the table. Standalone files can also be compiled using `lake env lean` in that pinned environment. The exact-target checks are the authoritative records for this batch.

Source statements are attributed individually and carry the original Stack Exchange licenses; see the source headers and metadata. Supplemental candidates rejected because of existing pending proofs are not counted among these ten results.
