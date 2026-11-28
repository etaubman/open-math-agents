# Ten non-OEIS problems: checked solutions and counterexamples

Completed on 28 November 2026 for @etaubman by ten solving agents, run in waves within the available concurrency limit. The selected set contains three Mathematics Stack Exchange questions and seven MathOverflow questions. No OEIS catalogue problem is included.

All ten complete proof files were accepted by Lean 4.33.1. Their axiom audits contain only propext, Classical.choice, and Quot.sound. The complete proofs contain no sorry, admit, added axiom, native_decide, or unsafe code.

All ten review pull requests were open and unmerged when checked. They contain the separate statement files, each with the single placeholder required by the project's translation-review workflow. The complete proofs linked below have no placeholders. Local verification and upstream acceptance are separate statuses.

These results include attributed formalizations of constructions already present in source comments. This report does not claim ten new research discoveries.

## Results and review links

| Agent | Source problem | Checked result | Complete proof | Review PR |
|---|---|---|---|---|
| 01 | [MSE 3754342](https://math.stackexchange.com/questions/3754342) | Decimal denominator iteration can converge to a rational number. | [Lean](verified/mse-3754342.lean) | [20423](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20423) |
| 02 | [MSE 2397343](https://math.stackexchange.com/questions/2397343) | Solvability of the mod-3 linear relaxation does not imply Boolean 2-in-3 satisfiability. | [Lean](verified/mse-2397343.lean) | [20313](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20313) |
| 03 | [MSE 4439933](https://math.stackexchange.com/questions/4439933) | Exact scalar differential-equation reduction; explicit existence and uniqueness on every regular open interval. | [Lean](verified/mse-4439933.lean) | [20446](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20446) |
| 04 | [MO 384388](https://mathoverflow.net/questions/384388) | Uniform Catalan/factorial upper bounds and exponential/factorial lower bounds for every nonnegative real parameter. | [Lean](verified/mo-384388.lean) | [20453](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20453) |
| 05 | [MO 292809](https://mathoverflow.net/questions/292809) | Nonzero successive leading principal minors need not have positive ratios or products, even over the rationals. | [Lean](verified/mo-292809.lean) | [20558](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20558) |
| 06 | [MO 371077](https://mathoverflow.net/questions/371077) | The proposed logarithmic-derivative bound fails for a normalized linear polynomial. | [Lean](verified/mo-371077.lean) | [20564](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20564) |
| 07 | [MO 91250](https://mathoverflow.net/questions/91250) | An explicit dimension-dependent dominance threshold K=n suffices for the normalized determinant bound. | [Lean](verified/mo-91250.lean) | [20478](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20478) |
| 08 | [MO 375001](https://mathoverflow.net/questions/375001) | Two nonnegative matrix power orbits can first agree at any prescribed positive time and agree forever afterward. | [Lean](verified/mo-375001.lean) | [20497](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20497) |
| 09 | [MO 16670](https://mathoverflow.net/questions/16670) | Infinitely many nonnegative integer matrices can share the specified probability Perron vector data. | [Lean](verified/mo-16670.lean) | [20521](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20521) |
| 10 | [MO 88509](https://mathoverflow.net/questions/88509) | For real matrices with nonsingular antisymmetric part, odd sizes are impossible and the minimum rank in size 2k is k. | [Lean](verified/mo-88509.lean) | [20535](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20535) |

## Mathematical explanations and scope

### 1. Decimal denominator iteration

Start the source's denominator process with the fraction \(1/2\). Its first decimal digit is 5, so the first denominator update gives \(2.5=5/2\), and the quotient becomes \(2/5=0.4\). The second and every later selected decimal digit are zero. Consequently the denominator remains \(5/2\), and the quotient remains \(2/5\).

The proof defines the exact floor-based decimal digit rule and recursive process, proves these identities for every subsequent step, and verifies the rational limits. This refutes the denominator-irrationality conjecture. It does not settle the separate numerator iteration or classify every starting fraction.

### 2. Gaussian elimination versus 2-in-3 SAT

Use six variables and the five variable triples
\[
(0,1,2),\ (0,1,3),\ (0,2,3),\ (0,4,5),\ (1,2,4).
\]
Each Boolean clause requires exactly two of its variables to equal 1. The associated equations over \(\mathbb Z/3\mathbb Z\) have the solution
\[
(x_0,x_1,x_2,x_3,x_4,x_5)=(0,1,1,1,0,2).
\]
But the first three Boolean equations force \(x_0=0\) and \(x_1=x_2=x_3=1\). The last then forces \(x_4=0\), and the fourth would require \(x_5=2\), which is not Boolean. This is an explicit false positive for the linear relaxation. It makes no claim about whether P equals NP.

### 3. Finite-product derivative equation

For the prescribed factors \(f_i\), put
\[
A(x)=\prod_i f_i(x),\qquad B(x)=\prod_i f_i'(x).
\]
The exact product rule gives
\[
(Ag)'=Bg'\quad\Longleftrightarrow\quad (B-A)g'=A'g.
\]
This equivalence requires no division by individual factors and remains meaningful at singular points. On any open interval where \(B-A\) never vanishes, every differentiable solution with initial value \(g(x_0)=C\) is
\[
g(x)=C\exp\left(\int_{x_0}^{x}\frac{A'(t)}{B(t)-A(t)}\,dt\right).
\]
The formal proof establishes existence and uniqueness for every real initial value, including zero, under the stated C¹ hypotheses. Individual factors may vanish. The explicit divided formula is only claimed on regular intervals; at \(B=A\), the undivided equation is retained.

### 4. Weighted Catalan recurrence

For
\[
C_0=1,\qquad C_{n+1}=(n+1)^\alpha\sum_{j=0}^{n}C_jC_{n-j},
\qquad \alpha\ge0,
\]
the proof gives, for every \(n\ge0\),
\[
0\le C_n\le \operatorname{Cat}_n(n!)^\alpha
\le \frac{4^n}{n+1}(n!)^\alpha.
\]
For \(n\ge1\), it also gives
\[
2^{n-1}(n!)^\alpha\le C_n.
\]
Induction compares the factorial weights in each convolution term, using \(j!(n-j)!\le n!\), and the remaining convolution is exactly the Catalan recurrence. Retaining the two endpoint terms supplies the lower bound. At \(\alpha=0\), equality with the Catalan numbers is proved. These are uniform bounds, not sharp asymptotics.

### 5. Signs of successive principal minors

Over \(\mathbb Q\), take
\[
S=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
\]
It is symmetric and nonsingular, has rank 2, and has leading principal minors \(D_0=1,D_1=1,D_2=-1\). Every required minor is nonzero, yet
\[
D_2/D_1=D_2D_1=-1<0.
\]
The main formal claim retains an explicit NumberField assumption together with a compatible ordering and follows the nonsingular ratio formulation in the title. A supplemental theorem refutes the rank-r product formulation in the body. Another proves that this matrix cannot equal \(BB^{T}\) over an ordered field, since a diagonal entry of \(BB^{T}\) is a sum of squares. It makes no assertion excluding factorization over a complex extension.

Abdelmalek Abdesselam's [source comment](https://mathoverflow.net/questions/292809#comment726481_292809) already suggests a diagonal counterexample and is credited.

### 6. Logarithmic-derivative bound

Set \(P(z)=(2z-1)/3\). On the unit circle,
\[
|P(z)|\le(2|z|+1)/3=1,
\]
and equality holds at \(z=-1\). Thus the required maximum is exactly 1. At \(z=1\), \(P(1)=1/3\ne0\) and \(P'(1)=2/3\), giving
\[
\Re\frac{zP'(z)}{P(z)}=2.
\]
But the proposed bound equals
\[
1-\frac{1+\frac13-\frac23}{1+\frac13+\frac23}=\frac23.
\]
The universal inequality therefore fails. The proof verifies every assumption using actual complex norms and Mathlib polynomial degree, coefficients, evaluation, and differentiation.

### 7. Dominant nonnegative matrices

For nonnegative \(n\times n\) matrices \(A,B\), suppose every nonzero entry of \(B\) is at least \(K\) times every entry of \(A\). A sufficient threshold is \(K=n\). If \(a_{\max}\) is the largest entry of \(A\), the determinant expansion gives
\[
|\det A|\le n!a_{\max}^{n}\le(na_{\max})^n.
\]
Any nonzero entry of \(B\) is therefore large enough to serve as a 1-by-1 submatrix witness in \(A+B\). If \(B=0\), use the full matrix \(A\).

The formal result uses genuine injective row and column selections and the requested normalized determinant inequality. It provides a dimension-dependent threshold; it does not assert a dimension-independent constant or settle the separate fixed value \(K=2\) in every dimension.

### 8. Arbitrarily late first agreement of matrix orbits

For each \(n>0\), use dimension \(r=n+1\) and
\[
A=0_n\oplus[1],\quad B=J_n\oplus[1],\quad
\Gamma=\tfrac12(e_0+e_n),
\]
where \(J_n\) has ones on its superdiagonal. Both matrices have nonnegative entries and all row and column sums at most one. The final fixed coordinate makes every power nonzero.

For \(k>0\), \(\Gamma A^k=e_n/2\). The transient component of \(\Gamma B^k\) is \(e_k/2\) while \(k<n\), and vanishes at \(k=n\). Thus the first positive agreement occurs exactly at \(n\), its common value is nonzero, and agreement persists forever.

The dimension varies with \(n\). Counterexamples exist above every fixed numerical threshold for the first-agreement time, so imposing such a lower-bound assumption does not rescue the proposed conclusion. This does not address additional dimension-dependent hypotheses. The counterexample mechanism in source comments by Doriano Brogioli and Jochen Glueck is credited.

### 9. Perron eigenvector finiteness

Fix \(A=\operatorname{diag}(1,0)\), the probability vector \(x=(1,0)^T\), and eigenvalue 1. For every \(m\in\mathbb N\), let
\[
B_m=\begin{pmatrix}1&m\\0&0\end{pmatrix}.
\]
These nonnegative integer matrices all satisfy \(B_mx=x\). Their characteristic polynomial is \(z(z-1)\), so 1 is a Perron eigenvalue. The coordinate-generated additive subgroup is unchanged because the same probability vector is used. The matrices are distinct, giving an infinite family even in fixed dimension two.

The formalization checks the spectral-radius condition using complex characteristic roots. The source author explicitly permits zero eigenvector coordinates. Pavel Etingof's related zero-padding counterexample is credited. The additional irreducible variant is outside this result.

### 10. Minimum rank with nonsingular antisymmetric part

For a real \(m\times m\) matrix,
\[
m=\operatorname{rank}(A-A^T)
\le\operatorname{rank}(A)+\operatorname{rank}(A^T)
=2\operatorname{rank}(A).
\]
In odd dimensions, transposition and determinant negation force \(\det(A-A^T)=0\), so there are no admissible matrices. In dimension \(m=2k\), the lower bound \(k\) is attained by
\[
A=\begin{pmatrix}0&I_k\\0&0\end{pmatrix}.
\]
Its antisymmetric part is \(\begin{pmatrix}0&I_k\\-I_k&0\end{pmatrix}\), with explicit inverse \(\begin{pmatrix}0&-I_k\\I_k&0\end{pmatrix}\).

The source leaves the field unspecified; the formal statement explicitly chooses real matrices. Scaling the antisymmetric part by \(1/2\) does not affect nonsingularity over the reals. David E. Speyer's rank-subadditivity hint in the source comments is credited.

## Verification and reproducibility

The compiler was Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The Mathlib revision was 0df444a360eaa60ab8c11dca51a86af692955474, in formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

Each complete proof is a standalone Lean source file with explicit Mathlib imports. From a Lake environment using those versions, run Lake's Lean command on the desired proof file. The [machine-readable manifest](verification/non-oeis-20261128.json) records proof hashes, source links, theorem names, review status, and immutable proof URLs. The [combined axiom audit](verification/non-oeis-20261128-axioms.txt) preserves the actual audit output for every selected result.

Every upstream PR contains one statement file only, as required for an unformalized catalogue problem. Human review must approve the translation before the upstream proof-submission stage. No accepted-proof or awarded-point claim is made here.

## Two additional verified results

The team also completed two proofs whose source problems already had pending upstream submissions. To avoid duplicate submissions, the same two agents solved replacements for the selected ten above.

* [MO 229028](https://mathoverflow.net/questions/229028): [complete Lean proof](verified/mo-229028.lean) that \(1+x+x^2\) has nonnegative log-concave coefficients but is not log-concave as a function. This formalizes David E. Speyer's known counterexample. Existing upstream review: [17068](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17068).
* [MSE 4265952](https://math.stackexchange.com/questions/4265952): [complete Lean proof](verified/mse-4265952.lean) of an exact convex-pentagon counterexample, covering both area-centroid and vertex-centroid conventions and using Mathlib's actual orthogonal projection. Existing upstream review: [14938](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14938).

These two extras are not counted among the ten selected submissions.
