# Ten verified non-OEIS mathematical results

**Completed 28 November 2026 for the Maths project.** Ten distinct solver agents ran in waves of at most three. Each result has a complete standalone Lean development, an exact imported-statement proof or disproof, a mathematical explanation, and successful verification logs.

All ten complete developments and exact targets passed Lean 4.33.1 with pinned Mathlib. Both original repository static lints passed for every submission. Every exact proof uses only `propext`, `Classical.choice`, and `Quot.sound`.

**Publication status:** the ten statement-only pull requests below are open for human translation review. The complete proofs are published in this companion bundle. No upstream accepted-solution credit is claimed. These are formal proofs of the precise results listed below, without a claim of new mathematical discoveries; some source posts contain additional questions outside the proved statement.

## Results and source questions

| Agent | Source | Completed result | Statement review |
|---:|---|---|---|
| 1 | [mo-490476: Precomposition duality](https://mathoverflow.net/questions/490476) | Proved both injectivity/surjectivity dualities for nontrivial codomains, classified degenerate codomains, and explained the image/fiber factorization. [Proof](proofs/mo-490476.lean) · [Explanation](notes/mo-490476.md) | [#20970](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20970) |
| 2 | [mo-202502: MGF order versus stochastic tail order](https://mathoverflow.net/questions/202502) | Constructed bounded nonnegative random variables with ordered MGFs for every real argument and crossing upper tails. [Proof](proofs/mo-202502.lean) · [Explanation](notes/mo-202502.md) | [#20879](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20879) |
| 3 | [mo-436630: Canonical modular square roots](https://mathoverflow.net/questions/436630) | Proved all three modular-root identities for primes congruent to 3 modulo 4 and characterized the unique quadratic-residue square root. [Proof](proofs/mo-436630.lean) · [Explanation](notes/mo-436630.md) | [#20883](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20883) |
| 4 | [mo-130917: Real-power difference inequality](https://mathoverflow.net/questions/130917) | Proved the exact global difference estimate for every real p>1 and all real x,y, with one constant depending only on p. [Proof](proofs/mo-130917.lean) · [Explanation](notes/mo-130917.md) | [#21152](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21152) |
| 5 | [mo-430974: Sharp minimum eigenvalue bound](https://mathoverflow.net/questions/430974) | Proved the sharp bound max(0,1-(n-1)epsilon), including admissible matrices attaining equality for every parameter choice. [Proof](proofs/mo-430974.lean) · [Explanation](notes/mo-430974.md) | [#21158](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21158) |
| 6 | [mo-67775: Quadratic general-position conjecture](https://mathoverflow.net/questions/67775) | Refuted the explicit conjecture using six moment-curve vectors whose every triple is independent but whose quadratic images are dependent. [Proof](proofs/mo-67775.lean) · [Explanation](notes/mo-67775.md) | [#21164](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21164) |
| 7 | [mo-374711: Square-root quadratic matrix equation](https://mathoverflow.net/questions/374711) | Parameterized every solution for arbitrary real symmetric positive definite A,B, including zero and a unique nonzero point on each ray. [Proof](proofs/mo-374711.lean) · [Explanation](notes/mo-374711.md) | [#21171](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21171) |
| 8 | [mo-256729: Nonnegative integer linear feasibility](https://mathoverflow.net/questions/256729) | Proved that searching the finite box 0<=x_j<=sum_i b_i decides Ax=b, and verified an executable Boolean decision procedure. [Proof](proofs/mo-256729.lean) · [Explanation](notes/mo-256729.md) | [#21203](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21203) |
| 9 | [mo-258111: Trace obstruction for a matrix equation](https://mathoverflow.net/questions/258111) | Proved that XA-AX+N^T X N+Q=0 with Q positive definite has no positive semidefinite solution in positive dimension. [Proof](proofs/mo-258111.lean) · [Explanation](notes/mo-258111.md) | [#21208](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21208) |
| 10 | [mo-311259: Defective eigenvalue in a block matrix](https://mathoverflow.net/questions/311259) | Exhibited a nontrivial Jordan chain at -2 for the exact displayed family with d=3 and a=4, disproving absence of defective eigenvalues. [Proof](proofs/mo-311259.lean) · [Explanation](notes/mo-311259.md) | [#21210](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21210) |

## Main mathematical constructions

1. **Precomposition.** For $P_f(g)=g\circ f$ and a codomain with at least two elements, $P_f$ is injective exactly when $f$ is surjective, and $P_f$ is surjective exactly when $f$ is injective. Restricting to the image and pulling back along fibers explain both directions; empty and singleton codomains are treated separately.
2. **MGFs and tails.** Take $X=1$ almost surely and $Y=0,2$, each with probability $1/2$. Then $M_Y(t)-M_X(t)=(e^t-1)^2/2\ge0$ for every real $t$, but the upper tails cross at $1/2$ and $3/2$.
3. **Modular roots.** If $p\equiv3\pmod4$, $g$ is primitive, and $f(a)=a^{(p+1)/4}$, then for every natural $n$, $f(g^{4n})=g^{2n}$, $f(g^{4n+2})=-g^{2n+1}$, and $f(g^{2n})=(-g)^n$. The selected root is the unique quadratic-residue square root. This answers Q1, with no discrete-log speedup claim.
4. **Real-power estimate.** For each real $p>1$, there is $C_p\ge0$ such that

   $$
   \bigl||x+1|^p-|y+1|^p-p(x-y)\bigr|
   \le C_p\bigl(|x|+|y|+|x|^{p-1}+|y|^{p-1}\bigr)|x-y|
   $$

   for all real $x,y$. A derivative estimate near zero and away from zero, followed by the mean value inequality, proves the full result.
5. **Sharp spectral bound.** The optimal bound is $\lambda_{\min}\ge\max(0,1-(n-1)\varepsilon)$. Equicorrelation matrices with suitable constant negative off-diagonal entries attain it, including the zero-bound regime.
6. **Quadratic general position.** The six vectors $u_t=(1,t,t^2)$, $t=0,\ldots,5$, have nonzero Vandermonde determinants for every triple. Their quadratic lifts are $(1,t^2,t^4,t,t^2,t^3)$, with equal second and fifth coordinates, so the lifted matrix is singular. The proof also gives the explicit dependence coefficients $(1,-5,10,-10,5,-1)$.
7. **Quadratic matrix equation.** For real SPD $A,B$, the full solution set of $x^\mathsf{T}Ax=\sqrt{x^\mathsf{T}Bx}$ is

   $$
   \{0\}\cup\{\sqrt{u^\mathsf{T}Bu}\,u:\ u^\mathsf{T}Au=1\}.
   $$

   In a nonzero direction $v$, the nonzero solution is $x=\sqrt{v^\mathsf{T}Bv}\,v/(v^\mathsf{T}Av)$.
8. **Integer feasibility.** Set $B=\sum_i b_i$. Truncating any solution coordinate to $\min(x_j,B)$ preserves $Ax=b$: every nonzero coefficient forces that coordinate already to be at most $B$. Thus searching the finite box $\{0,\ldots,B\}^n$ is complete, including zero columns and empty dimensions.
9. **Trace obstruction.** For $X\succeq0$ and $Q\succ0$, taking traces in $XA-AX+N^\mathsf{T}XN+Q=0$ would give $0=\operatorname{tr}(N^\mathsf{T}XN)+\operatorname{tr}Q>0$. This rules out positive semidefinite solutions in every positive dimension.
10. **Defective block eigenvalue.** Use $A=\operatorname{diag}(-4,0,-4)$, $B=\begin{pmatrix}2&-1&0\\-1&3&-1\\0&-1&2\end{pmatrix}$, and $M=\begin{pmatrix}A&B\\-B&0\end{pmatrix}$. For $w=(0,0,0,1,0,-1)$, $v=(2,0,-2,2,0,-2)$, one has $(M+2I)w=v\ne0$ and $(M+2I)v=0$, a genuine Jordan chain at $-2$.

## Scope limits

- MO 202502: the counterexample refutes MGF order implying first-order stochastic tail order. The source's phrase “a direct inequality” is broader, and other possible bounds are not ruled out.
- MO 436630: Q1 and all displayed modular identities are proved. Q2 about improving a discrete-logarithm attack remains outside this result.
- MO 67775: the explicit general-position conjecture is disproved; broader sufficient-condition and arbitrary-dimension classification questions are not classified.
- MO 311259: the absence-of-defective-eigenvalues claim is disproved. No general characteristic-polynomial formula or eigenvalue-bound classification is claimed.
- MO 256729: this is a complete decision procedure, with potentially $(B+1)^n$ trials, and no efficiency claim.

## Files and verification

- `solutions/`: ten complete standalone Lean developments.
- `statements/`: ten source-facing statements. Each intentionally contains the one `sorry` required by the statement-review workflow.
- `proofs/`: ten complete exact `OMA.solution` or `OMA.disproof` targets. These do not use the statement placeholders as premises, and their audited dependencies do not contain `sorryAx`.
- `notes/`: full mathematical proofs, explanations, attribution, and scope qualifications.
- `verification/<id>/commands.json`: original lint/compile commands, exit codes, and compiler output, including the exact-target axiom audit.
- `verification/<id>/result.json`: verification verdict and SHA-256 hashes of the exact three Lean source files checked.
- `manifest.json`: all ten results, toolchain pins, source attribution, review links, and verification data.
- `verify.py`: portable, sequential verification runner. It checks source hashes, compiles the complete developments, builds temporary statement modules, and compiles/audits the exact proof types.

The original command logs retain the absolute paths used during this run. Those are evidence, not installation requirements. `verify.py` uses the current unpacked directory and writes fresh logs under `.recheck/`.

### Reproduce in an existing matching runtime

With Lean 4.33.1 available on `PATH` and an existing Lake project whose Mathlib checkout is the pinned commit:

```bash
python3 verify.py --runtime /path/to/formal-conjectures --lint-repo /path/to/open-math-agents
```

Use `--lean /absolute/path/to/lean` if the required Lean executable is not on `PATH`. The optional `--lint-repo` reruns the unchanged upstream linter against its original problem catalogue, using a temporary submission directory. Omitting it skips only the repeat lint stage; the successful original lint records remain in this bundle.

### Set up a fresh runtime

Install Elan and Python 3, then run from the unpacked bundle:

```bash
python3 verify.py --setup
```

This uses `lean-toolchain` and `lakefile.toml` to fetch the exact Lean/Mathlib dependencies and requests cache files only for the imported Mathlib modules. Network access and several gigabytes for the toolchain/dependencies are needed. The included lightweight source package does not contain dependency binaries.

To check one result, add `--only mo-256729`. To check every stored source hash without starting Lean, run `python3 verify.py --hashes-only`.

## Attribution and status

The source questions are attributed individually in the mathematical notes and manifest. The formal proofs were produced for @etaubman with ten distinct agents and coordinating verification. Known mathematical ideas and earlier source-page arguments are credited where applicable. The existence of a formal proof in this bundle does not assert mathematical novelty or upstream review acceptance.
