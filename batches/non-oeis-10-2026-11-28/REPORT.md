# Non-OEIS proof bundle: mathematical report

## Scope and status of this snapshot

This report describes **ten primary results and two supplemental verified proofs**. Each section is keyed by its catalogue ID so that the mathematical record remains clear as batch selections change. “Primary” identifies the current batch selection; it does not mean that a statement or proof has been accepted by the public project.

Two results are retained as supplemental work because of overlapping submissions discovered during coordination:

- **mo-88509:** another run under the same GitHub account submitted the problem concurrently in [PR 20535](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20535).
- **mo-291544:** the problem was already solved in the earlier [PR 9393](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/9393).

Neither is counted here as a new distinct primary submission. The two primary replacements are **mo-454408** and **mo-323234**, documented in their own sections below. This document makes no claim of ten new accepted solutions or mathematical priority.

The central verification records in `verification/<id>.json` document the completed exact-target checks and their axiom audits. The verified public proof declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The submission proofs use the exact statement type through `type_of%`; their dependencies do not include the statement template's intentional placeholder. The checks use the project's Lean 4.33.1 environment. Preparing this report did not rerun those checks; final verification and publication status are maintained separately by the coordinator.

The accompanying [semantic review](SEMANTIC_REVIEW.md) compares the formal targets with the actual source questions. Several sources ask broader questions alongside a precise conjecture. The descriptions below identify exactly which assertion was proved or refuted and retain the necessary interpretation qualifications.

### Reading the formal record

A positive result exports `OMA.solution`; a negative result exports `OMA.disproof`, proving the logical negation of the corresponding formal statement. For an existential bound, a disproof must therefore address the bound's quantifiers. The inverse-submatrix family defeats every proposed uniform constant, while the Egyptian-fraction family defeats every proposed denominator bound with all permitted inputs fixed. These are different assertions from checking a single numerical example against one chosen constant.

The statement templates and proof files have separate roles. A template records the mathematical target for review and contains the single theorem placeholder required by that workflow. The independent proof is checked against its exact type. The recorded axiom audits distinguish that placeholder from the completed proof: the public proof declarations do not depend on an unproved assertion. Kernel verification establishes the formal implication; source review establishes why that implication represents the question being discussed.

Some developments contain useful helper theorems beyond their public entry point. The report identifies those separately, notably the infinite totient liminf, the permutation-invariant matrix counterexample, the conditional Egyptian-fraction bound, and the exact determinant identity. Mathematical explanations can also extend beyond a named checked declaration; where that distinction matters, it is stated explicitly. Public acceptance, duplicate detection, and priority are separate from proof validity. The source links and attributions remain part of the record even where the underlying argument was already known.

## mo-245620 — Strict confidence bound: counterexample

**Status: primary.** Source: PThomasCS, [“Is this extension of Hoeffding's inequality known?”](https://mathoverflow.net/questions/245620/is-this-extension-of-hoeffdings-inequality-known).

The proposed assertion concerns independent identically distributed observations in an interval $[a,b]$. It replaces the fixed upper endpoint in a lower confidence bound for the expectation by the largest observed sample. Its event is

$$
\mathbb E[X_1]>
\frac1n\sum_{i=1}^nX_i
-(\max_iX_i-a)\sqrt{\frac{\log(1/\delta)}{2n}},
$$

and the asserted probability is at least $1-\delta$, for $0<\delta\le1/2$.

**Verified result.** The literal displayed universal assertion is false. Take a one-point probability space, one observation $X_1=0$, the interval $[0,1]$, and $\delta=1/2$. Measurability, independence, identical distribution, and the interval restriction all hold. The expectation and sample mean are zero. The sample maximum minus the lower endpoint is also zero, so the correction vanishes.

The event becomes $0>0$, whose probability is zero. The claimed lower bound is $1/2$, giving a contradiction. The Lean target represents every positive sample size and uses actual probability measures, sample maxima, and integrals.

**Qualification.** This is a boundary defect caused by the strict comparison and a permitted constant variable at the lower endpoint. The proof does not refute the corresponding non-strict formula, ordinary Hoeffding's inequality, or a broader concentration theorem. The original post also asks about literature attribution; the formal result addresses the validity of its displayed formula rather than that historical question.

## mse-2360165 — Totient liminf between twin primes

**Status: primary.** Source: user56983, [“Euler Totient of Numbers Between Twin Primes”](https://math.stackexchange.com/questions/2360165/euler-totient-of-numbers-between-twin-primes).

The source considers $\lambda$ such that $\lambda-1$ and $\lambda+1$ are prime and asks about a comparison between $\varphi(\lambda)$ and a later liminf. It explicitly defines liminf by sending the lower cutoff to infinity.

**Verified result.** In the extended natural numbers,

$$
\liminf_{k\to\infty}\varphi(\lambda+k+1)=+\infty
$$

for every natural $\lambda$. Consequently the source's displayed inequality holds, without using the twin-prime hypotheses.

The proof establishes the elementary estimate

$$
n\le2\varphi(n)^2.
$$

For odd prime powers the stronger inequality $n\le\varphi(n)^2$ holds. Powers of two require the factor two. Multiplicativity, together with the fact that two coprime factors cannot both be even, combines these estimates. For any finite threshold $B$, the inequality implies that $n>2B^2$ forces $\varphi(n)>B$. Every fixed tail therefore eventually exceeds every finite threshold.

The Lean development proves both the estimate and the infinite liminf; its final theorem then discharges the source statement. Extended natural numbers preserve the infinite limit explicitly.

**Attribution and qualification.** The multiplicative estimate's Lean argument is adapted from Constantin Kogler's `odlyzko-poonen-lean`, commit `e79540e23d591907eed55268f1ada10340d1de69`, under the BSD Zero Clause license, as reproduced in the accepted `Green93.green_93.variants.konyagin` proof. This is a formalization of a known elementary consequence. It establishes no special property of twin-prime midpoints and does not assert $\varphi(\lambda)\le\varphi(n)$ for every individual $n>\lambda$.

## mo-295663 — Prescribed integer row and column sums

**Status: primary.** Source: Dominic van der Zypen, [“Representable integer matrices”](https://mathoverflow.net/questions/295663/representable-integer-matrices).

Given integer vectors $C,R\in\mathbb Z^n$, the question asks whether equality of their total sums suffices for an integer matrix with column sums $C$ and row sums $R$.

**Verified result.** The necessary condition is also sufficient:

$$
\exists M\in\mathbb Z^{n\times n}
\text{ with the prescribed margins}
\quad\Longleftrightarrow\quad
\sum_i C_i=\sum_i R_i.
$$

For positive dimension, use indices $0,\ldots,n-1$ and set

$$
M_{ij}=\begin{cases}
R_0-\sum_{k>0}C_k,&i=j=0,\\
C_j,&i=0,\ j>0,\\
R_i,&i>0,\ j=0,\\
0,&i>0,\ j>0.
\end{cases}
$$

Every row has its prescribed sum by construction. Every column except column zero does as well. The remaining column sums to $\sum_iR_i-\sum_{j>0}C_j=C_0$, using equality of the two totals. Conversely, summing a matrix by rows or by columns gives the same total.

The formal theorem includes $n=0$, handled by the empty matrix. It imposes no nonnegativity restrictions on the margins or entries. This supplies the full equivalence requested in the question through an explicit construction.

## mo-406611 — Inverse–Hadamard condition does not force triangularity

**Status: primary.** Source: Bee, [“When is $(I-X)^{-\top}\circ X=0$?”](https://mathoverflow.net/questions/406611/when-is-i-x-top-circ-x-0).

The source considers nonnegative matrices with zero diagonal and an invertible $I-X$. It asks which matrices satisfy the inverse-transpose Hadamard condition and proposes upper or lower triangularity as necessary.

**Verified result.** That proposed necessary condition is false, even after any simultaneous permutation of rows and columns. Let $X$ be the adjacency matrix of the undirected five-cycle:

$$
X=\begin{pmatrix}
0&1&0&0&1\\1&0&1&0&0\\0&1&0&1&0\\0&0&1&0&1\\1&0&0&1&0
\end{pmatrix}.
$$

Writing $J$ for the all-ones matrix, its inverse has the simple form

$$
(I-X)^{-1}=2I+X-J.
$$

The formal proof checks the inverse by multiplication. It is symmetric, and every position where $X$ equals one has inverse entry zero. Thus $(I-X)^{-\top}\circ X=0$.

Every simultaneous permutation preserves a symmetric pair of nonzero off-diagonal entries. Such a pair is incompatible with either upper or lower triangularity. The proof establishes this for every permutation, not only the displayed ordering.

**Scope.** This refutes the proposed necessity and the permutation-invariant refinement discussed in the source thread; it does not classify every solution. The development also checks $X\mathbf1=2\mathbf1$. That eigenvector equation, rather than a separately formalized assertion that the spectral radius equals two, is the checked spectral fact. It explains why the example does not conflict with the source's discussion under the additional assumption that spectral radius is below one.

## mo-350765 — Failure of a universal inverse-submatrix bound

**Status: primary.** Source: Learner, [“How close are inverses of sub-matrices of positive definite matrices?”](https://mathoverflow.net/questions/350765/how-close-are-inverses-of-sub-matrices-of-positive-definite-matrices).

The proposed comparison is

$$
\|(A_S)^{-1}-(B_S)^{-1}\|_{\max}
\lesssim\|A^{-1}-B^{-1}\|_{\max},
$$

where the norm is the largest absolute matrix entry and $S$ selects a principal submatrix.

**Verified result.** There is no positive constant uniform over dimensions, matrices, and principal subsets. Failure occurs already in dimension two. For real $t$, put

$$
P_t=\begin{pmatrix}t^2+1&t\\t&1\end{pmatrix},\qquad
Q_t=\begin{pmatrix}t^2+1&t\\t&2\end{pmatrix},\qquad
A_t=P_t^{-1},\quad B_t=Q_t^{-1}.
$$

These matrices are positive definite: the quadratic form of $P_t$ is $x^2+(tx+y)^2$, and that of $Q_t$ adds $y^2$. Their inverses remain positive definite.

The full inverses differ only in their bottom-right entry, so $\|A_t^{-1}-B_t^{-1}\|_{\max}=1$. Their upper-left entries are respectively $1$ and $2/(t^2+2)$. For the singleton principal subset selecting that entry,

$$
\|(A_t)_S^{-1}-(B_t)_S^{-1}\|_{\max}=t^2/2.
$$

This is unbounded. For any proposed $C>0$, choosing $t=C+1$ gives $t^2/2>C$.

**Interpretation.** The source explicitly says that the implicit constants do not depend on dimension. The formal target adopts the unrestricted uniform interpretation, also making the constant independent of the matrices and subset. That choice is stated in its header. The example disproves this interpretation; it does not exclude estimates with specified condition-number dependence or other matrix-dependent parameters. The elementwise norm is explicitly selected in Lean.

## mo-351449 — Spectral-radius equality need not give a common phase

**Status: primary.** Source: Julian, [“Case of equality in entrywise spectral radius bound”](https://mathoverflow.net/questions/351449/case-of-equality-in-entrywise-spectral-radius-bound).

If $|A_{ij}|\le B_{ij}$, the source recalls the spectral-radius inequalities and asks whether equality forces $A_{ij}=e^{i\phi}B_{ij}$ with one phase shared by all entries.

**Verified result.** No, even when every entry of $B$ is strictly positive. Take

$$
A=\begin{pmatrix}1&-1\\-1&1\end{pmatrix},\quad
B=\begin{pmatrix}1&1\\1&1\end{pmatrix},\quad
D=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$

Here $|A|=B$ entrywise and $A=DBD^{-1}$, with $D^{-1}=D$. Conjugacy gives identical spectra and therefore equal spectral radii. However, a common scalar multiplier would have to equal one from the upper-left entry and minus one from the upper-right entry. No scalar works, so no common complex phase works.

The formal development proves the conjugacy, equality of spectra, equality of spectral radii, entrywise absolute-value identities, positivity of $B$, and absence of a common scalar. It uses the spectrum definition directly rather than a numerical approximation.

**Qualification.** The result refutes the specific necessary condition. It does not classify every equality case. The strictly positive comparison matrix also addresses the reducibility concern raised in the source comments: that concern cannot rescue the proposed common-phase assertion. No claim of priority across the wider spectral theory literature is made.

## mo-233336 — Egyptian-fraction bounds require a positive residual

**Status: primary.** Source: Paul, [“Bounds for an Egyptian Fraction Inequality”](https://mathoverflow.net/questions/233336). Existing mathematical attribution: [Max Alekseyev's 2017 answer](https://mathoverflow.net/a/258622).

The question asks for a bound on an ordered denominator $x_j$, in terms of preceding denominators and rational endpoints $A\ge B>0$, when

$$
B\le\sum_{k=1}^n\frac1{x_k}\le A.
$$

**Verified main result.** No finite bound exists in general. Fix $n=2$, $A=2$, $B=1$, and $x_1=1$. For any proposed natural bound $M$, choose $x_2=M+1$. Then

$$
1\le1+\frac1{M+1}\le2,\qquad x_2>M.
$$

All permitted inputs to a bound remain fixed. This disproves universal boundedness, rather than merely refuting one candidate formula. The counterexample uses positive integers, so it remains valid under the usual stronger Egyptian-fraction convention.

**Additional checked bound.** Let $S=\sum_{k<j}1/x_k$ and $m=n-j+1$. If $S<B$, ordered positive denominators give

$$
B-S\le\sum_{k=j}^n\frac1{x_k}\le\frac m{x_j},
\qquad
x_j\le\frac m{B-S}.
$$

The development proves this for arbitrary positive rational denominators, hence also for integers. It also checks the equal-tail algebraic identity underlying sharpness: if the tail entries are $d>0$ and $B=S+m/d$, then $m/(B-S)=d$.

The equal-tail construction shows that the estimate cannot be uniformly improved. It does not promise attainment for every preassigned pair of endpoints and prefix. The longer accompanying solution explains the full feasible-prefix distinction mathematically; the formal main disproof uses the explicit fixed family, with the general positive-residual bound and sharpness identity as additional checked theorems. These arguments formalize the known source answer.

## mo-335144 — Dependent Bernoulli centered products

**Status: primary.** Source: Student, [“An inequality regarding centered Bernoulli random variables”](https://mathoverflow.net/questions/335144/an-inequality-regarding-centered-bernoulli-random-variables). Counterexample mechanism credited to James Martin's source comment 837278.

The question permits dependence among identically distributed Bernoulli variables with success probability $p<1/2$. It asks for a positive coefficient, possibly depending on their number, such that

$$
\mathbb E\!\left[\prod_i(V_i-p)\right]
\le C\,\mathbb E\!\left[\prod_iV_i\right].
$$

**Verified result.** The inequality fails for every real coefficient in one explicit three-variable example. Give each outcome $(1,0,0)$, $(0,1,0)$, and $(0,0,1)$ probability $1/3$. Every coordinate is Bernoulli$(1/3)$, so the marginals are identical and the success probability meets the hypothesis.

The uncentered product is always zero. The centered product is always

$$
\frac23\left(-\frac13\right)^2=\frac2{27}.
$$

Thus the proposed comparison becomes $2/27\le C\cdot0$, which is impossible. Allowing the coefficient to depend on the probability or the entire joint law does not repair this example.

The formal target places the coefficient after the number of variables and before the distribution. The proof constructs an actual Mathlib probability measure on three outcomes, verifies the Bernoulli marginals, and computes the Bochner integrals. No independence assumption is inserted.

**Attribution.** James Martin's existing comment describes the essential mechanism: a positive even number of zero coordinates makes the raw product vanish while the centered product remains positive. The explicit witness instantiates that observation. This is a formalization with preserved attribution, not a claim of a new mathematical counterexample.

## mo-88509 — Minimum rank with nonsingular antisymmetric part

**Status: supplemental; overlapping concurrent submission, PR 20535.** Source: lugica, [“minimum rank of a general matrix”](https://mathoverflow.net/questions/88509/minimum-rank-of-a-general-matrix).

**Verified result.** Over any field with characteristic different from two, such a matrix can exist only in even dimension $m=2r$, and the minimum rank is exactly $r$.

Let $S=A-A^T$. Nonsingularity and the rank inequality give

$$
m=\operatorname{rank}S
\le\operatorname{rank}A+\operatorname{rank}A^T
=2\operatorname{rank}A.
$$

For odd $m$, the identity $S^T=-S$ implies $\det S=(-1)^m\det S=-\det S$, contradicting nonsingularity when two is nonzero.

Sharpness is attained in every even dimension by

$$
U=\begin{pmatrix}0&I_r\\0&0\end{pmatrix},\qquad
U-U^T=\begin{pmatrix}0&I_r\\-I_r&0\end{pmatrix}.
$$

The first matrix has rank $r$; the second is invertible. The formal theorem proves parity, the lower bound, and witnesses in all even dimensions, including dimension zero.

The source leaves the field unspecified. The chosen statement covers the usual real and complex settings and every field where division by two is available. Nonsingularity of $(A-A^T)/2$ is then equivalent to the formal determinant condition. Characteristic two is outside its scope. This checked development is retained for completeness and is not counted as a distinct primary submission in this snapshot.

## mo-291544 — Determinant product inequality

**Status: supplemental; already solved in PR 9393.** Source: Martin, [“Strange determinant inequality”](https://mathoverflow.net/questions/291544/strange-determinant-inequality-detc-xa-detc-xa-le-det-c2).

For a real three-by-three matrix $C$, the all-ones matrix $J$, and real $x$, the question asks whether

$$
\det(C+xJ)\det(C-xJ)\le\det(C)^2.
$$

**Verified result.** The inequality follows from the stronger exact identity

$$
\det(C+xJ)\det(C-xJ)
=\det(C)^2-\left[x\bigl(\det(C+J)-\det C\bigr)\right]^2.
$$

Multilinearity explains why $\det(C+xJ)$ is affine in $x$: any expansion term selecting at least two columns from $J$ has repeated columns and vanishes. Writing the affine expression as $d+xs$, the product at $x$ and $-x$ is $d^2-x^2s^2$. The formal proof verifies the affine identity through the exact three-by-three determinant expansion and ring normalization, then uses nonnegativity of the square.

No invertibility assumption is needed, so singular matrices and negative parameters are covered. The source's ordered comparison is interpreted over real matrices.

**Attribution and status.** The thread's comments already contain the determinant-lemma and subtract-a-square arguments: Terry Tao points to the lemma, Vladimir Dotsenko gives the square argument, and Rodrigo de Azevedo notes the adjugate correction. This is a complete checked formalization of that known argument. Its earlier project solution is why it remains supplemental rather than contributing to the primary-result count.

## mo-454408 — Entrywise absolute values can increase the proposed trace

**Status: primary replacement.** Source: Wayne, [“An inequality related to matrix trace”](https://mathoverflow.net/questions/454408/an-inequality-related-to-matrix-trace). The negative answer is already established in [Toni Mhax's answer](https://mathoverflow.net/a/454579); the formalization uses a direct rational witness.

The proposed inequality is

$$
\operatorname{tr}\!\left(A\left|A^TU\Sigma U^T\right|\right)
\le\operatorname{tr}(AA^TU\Sigma U^T),
$$

where absolute value is entrywise, $U$ is orthogonal, and $\Sigma$ is diagonal with nonnegative entries.

**Dimension convention.** The source labels $A$ as $m\times n$ and $U$ as $n\times n$, but its displayed products require $U$ to be $m\times m$. The formal target states that correction explicitly. The counterexample is square, so it also refutes the source's literal dimensionally valid case without relying on the correction.

Take

$$
A=\begin{pmatrix}2&0\\1&0\end{pmatrix},\quad
U=\begin{pmatrix}3/5&4/5\\-4/5&3/5\end{pmatrix},\quad
\Sigma=\begin{pmatrix}25&0\\0&0\end{pmatrix}.
$$

Then $U^TU=I$, and the diagonal of $\Sigma$ is nonnegative. Direct multiplication gives

$$
U\Sigma U^T=\begin{pmatrix}9&-12\\-12&16\end{pmatrix},
\qquad
A^TU\Sigma U^T=\begin{pmatrix}6&-8\\0&0\end{pmatrix}.
$$

The left trace is $20$, while the right trace is $4$. The proposed inequality therefore fails. The formal proof checks orthogonality, nonnegativity, entrywise absolute values, and both traces exactly. The zero diagonal entry of $\Sigma$ is permitted by the source's nonnegativity hypothesis. This result preserves the existing negative-answer attribution and makes no priority claim.

## mo-323234 — Equality in the r = 2 Araki–Lieb–Thirring inequality

**Status: primary replacement.** Source: MarcO, [“Equality condition for Araki–Lieb–Thirring inequality”](https://mathoverflow.net/questions/323234/equality-condition-for-araki-lieb-thirring-inequality). The equality criterion is explained by Mikael de la Salle in source comment 806565 and acknowledged by the asker in comment 806984.

The source discusses general exponents and explicitly identifies $r=2$ as the case of interest. The formal target resolves that requested case for **complex positive semidefinite matrices of every finite dimension**, including singular matrices:

$$
\operatorname{tr}((BAB)^2)=\operatorname{tr}(B^2A^2B^2)
\quad\Longleftrightarrow\quad AB=BA.
$$

Set $X=AB^2$. Cyclicity of trace and Hermitian symmetry identify the two sides with $\operatorname{tr}(X^2)$ and $\operatorname{tr}(XX^*)$. The development proves, for arbitrary complex square $X$, that equality between these two quantities holds exactly when $X=X^*$.

For the forward implication, the trace equality and its conjugate make

$$
\operatorname{tr}\bigl((X-X^*)^*(X-X^*)\bigr)=0.
$$

The trace of $Y^*Y$ vanishes only when $Y=0$, yielding Hermitian symmetry. Conversely, a Hermitian $X$ makes the two traces identical. Applying this to $AB^2$ characterizes equality by $AB^2=B^2A$.

The positive semidefinite hypothesis on $B$ then supplies the final step: $B$ is the positive square root of $B^2$, and a matrix commuting with $B^2$ commutes with that square root. The formal proof uses continuous functional calculus to establish this implication. The reverse direction follows by squaring the commutation relation.

**Scope and attribution.** The theorem is the full equality criterion for the explicitly requested $r=2$ case, over complex matrices and without an invertibility assumption. It does not assert an equality criterion for every real exponent $r\ge1$. Its trace-square helper is an equality of complex quantities, not an ordering of arbitrary complex traces. The argument formalizes the known solution in the source comments with attribution intact.
