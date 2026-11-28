# Ten solved problems in known mathematics

**Prepared 28 November 2026.** Ten distinct problem agents worked in waves on ten problems from Mathematics Stack Exchange, MathOverflow, and the International Mathematical Olympiad. All ten concern known, settled mathematics. None is an OEIS problem or an attempt to resolve an open research conjecture.

The complete formal deliverable is [`KnownMath.lean`](KnownMath.lean). It contains all ten proofs in separate namespaces, with shared imports collected at the beginning. The statements retain the relevant hypotheses of their source questions. The mathematical solutions are given below.

## Results

| # | Problem and source | Result |
|---|---|---|
| 1 | [Nilpotent matrices](https://math.stackexchange.com/questions/5061367) | Explicit rational matrices have nilpotent summands and sum, but nonnilpotent product. |
| 2 | [Consecutive bases raised to positive powers](https://mathoverflow.net/questions/471586) | Every integer at least 133 has such a representation; exponents 1 and 2 suffice. |
| 3 | [Bipartite graphs and hypercubes](https://math.stackexchange.com/questions/4653200) | The five-vertex graph K₂,₃ is a counterexample to universal induced embeddability. |
| 4 | [Continuous bijections](https://math.stackexchange.com/questions/457918) | A continuous bijection from a compact Hausdorff space can be neither open nor closed when the target is unrestricted. |
| 5 | [Eventually prime-valued polynomials](https://math.stackexchange.com/questions/3886252) | An integer polynomial eventually taking only positive prime values is a constant prime polynomial. |
| 6 | [The sum √2 + √3](https://math.stackexchange.com/questions/2475634) | It is irrational, using only the irrationality of √2. |
| 7 | [Commuting nilpotent matrices](https://math.stackexchange.com/questions/4698370) | If Aᵐ = Bⁿ = 0 and AB = BA, with m,n positive, then (A+B)ᵐ⁺ⁿ⁻¹ = 0. |
| 8 | [IMO 2000, Problem 2](https://www.imo-official.org/assets/documents/problems/2000/2000_eng.pdf) | The required cyclic inequality holds for positive a,b,c with abc = 1. |
| 9 | [A cyclic quotient by the center](https://math.stackexchange.com/questions/4200015) | If G/Z(G) is cyclic, it has exactly one element. |
| 10 | [Finite unions of proper subspaces](https://mathoverflow.net/questions/26) | Such a union cannot cover a vector space over an infinite field, in any dimension. |

## Verification and reproduction

**All ten solutions passed the final strict Lean check. All 29 audited declarations have only the permitted standard axioms, and the final compiler run produced no errors or warnings.**

The package pins **Lean 4.33.1** and **Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`**. See [`manifest.json`](manifest.json) for the exact proof hash, the ten source URLs, and 29 audited declarations. The final compiler output is in [`verification/axioms.log`](verification/axioms.log).

The audit runs with both `autoImplicit=false` and `relaxedAutoImplicit=false`. It requires a successful compiler exit and rejects any audited theorem depending on axioms other than Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. It also scans the proof source for unfinished or trust-bypassing constructs. This is a kernel check of the stated propositions, together with a human review that those propositions answer the selected questions.

To reproduce from this directory with Lean's `elan` toolchain manager available:

```sh
lake update
lake exe cache get
python3 verify.py
```

`verify.py` generates a temporary audit by appending `#print axioms` commands to the complete source. It checks the source hash against the manifest, verifies all 29 declarations, and writes a local result record. `lake build` can also build the `KnownMath` library. The original audit used the same pinned Mathlib checkout in an existing Lean environment; its evidence is included in this package.

Problem 9 explicitly reuses Mathlib's existing cyclic-center commutativity theorem, then derives the requested cardinality conclusion. All solutions use ordinary foundational library results. No claim of mathematical novelty, first formalization, catalogue acceptance, or upstream acceptance is made.

## 1. Nilpotent summands and sum, but not product

Take matrices over the rationals:

$$
A=\begin{pmatrix}0&1&0\\0&0&1\\0&0&0\end{pmatrix},\qquad
B=\begin{pmatrix}0&0&0\\1&0&0\\0&-1&0\end{pmatrix}.
$$

Direct multiplication gives

$$
A^3=B^3=(A+B)^3=0,\qquad AB=\operatorname{diag}(1,-1,0).
$$

Every power of the product has first diagonal entry 1, including the zeroth power. Consequently no power is zero, so the product is not nilpotent. This proves the requested existence statement, with explicit 3-by-3 rational matrices.

**Attribution:** The matrices appear in Tig la Pomme's answer of 2 May 2025 to MSE 5061367. The formal proof checks the entries and the argument about all powers.

**Main declaration:** `NilpotentSumProduct.solution`.

## 2. Every integer at least 133 is a sum of consecutive powers

We prove the stronger assertion that every integer \(a\ge133\) can be written

$$
a=2^{e_0}+3^{e_1}+\cdots+(c+2)^{e_c},\qquad e_i\in\{1,2\}.
$$

Write

$$
t_i=\frac{i(i+1)}2,\qquad T_n=\sum_{i=1}^{n}t_i,\qquad
B_n=\sum_{j=2}^{n+1}j=\frac{n(n+3)}2.
$$

**Subset-sum lemma.** For every \(n\ge8\), every integer in \([34,T_n-34]\) is a sum of distinct members of \(t_1,\ldots,t_n\).

For \(n=8\), the numbers are \(1,3,6,10,15,21,28,36\), with total 120. The explicit table in the appendix gives every sum from 34 through 60; taking complements gives 60 through 86. This proves the base case.

For the induction, subsets not using \(t_{n+1}\) cover \([34,T_n-34]\), while subsets using it cover
\([34+t_{n+1},T_n-34+t_{n+1}]\). The intervals have no integer gap because

$$
t_{n+1}+67\le T_n\qquad(n\ge8).
$$

This inequality holds at 8 and persists when \(n\) increases, since the increase of \(T_n-t_{n+1}\) is \(t_{n+1}-(n+2)\ge0\). Their union is the required interval for \(n+1\).

Now choose the largest \(n\ge8\) such that

$$
B_n+68\le a,\qquad B_n\equiv a\pmod2.
$$

The choice exists: \(B_8=44\) works for even \(a\ge133\), and \(B_{10}=65\) works for odd \(a\ge133\). There are only finitely many candidates because \(n\le B_n\le a-68\).

Increasing \(n\) by four preserves the parity of \(B_n\), and

$$
B_{n+4}-B_n=4n+14.
$$

Maximality therefore gives \(a<B_n+4n+82\). Thus the integer

$$
m=\frac{a-B_n}{2}
$$

satisfies \(34\le m\le2n+40\). The elementary bound \(T_n\ge2n+75\) for \(n\ge8\) implies \(m+34\le T_n\). The subset-sum lemma supplies distinct triangular numbers summing to \(m\).

Start with the baseline sum \(2+3+\cdots+(n+1)=B_n\). For every selected \(t_i\), replace the term \(i+1\) by \((i+1)^2\). Its increase is \(i(i+1)=2t_i\). The resulting sum is \(B_n+2m=a\), and every base has exponent 1 or 2.

**Scope and attribution:** MO 471586 asks for eventual existence; the sufficient bound 133 answers it completely. This is not an optimal-threshold claim. The proof develops the triangular-number method discussed in the known answers. In the parity/maximality step, advancing by four preserves parity; advancing by two would change it. The present proof uses the former throughout and does not rely on the source answer's claimed bound 122.

**Declarations:** `ConsecutivePowers.representation` and `ConsecutivePowers.solution`.

## 3. A bipartite graph that does not embed in a hypercube

Use \(K_{2,3}\), with two vertices on one side and three on the other. Coloring the two parts differently proves it is bipartite.

Represent vertices of a hypercube by subsets of its coordinate set; adjacency means symmetric difference of size one. Suppose an induced embedding of \(K_{2,3}\) existed. Translate all images by symmetric difference with the image of the first vertex in the two-element part. Translation preserves adjacency and sends that vertex to the empty set.

Its three neighbors must now be distinct singletons \(\{i\},\{j\},\{k\}\). Let \(S\) be the image of the other vertex in the two-element part. Injectivity gives \(S\ne\varnothing\), and it is adjacent to all three singletons.

If a nonempty \(S\) differs from \(\{i\}\) in exactly one coordinate, then \(i\in S\) and \(|S|=2\): if \(i\notin S\), the symmetric difference has size \(|S|+1\ge2\); if \(i\in S\), it has size \(|S|-1=1\). Applying this to all three distinct coordinates puts three elements in a two-element set, a contradiction.

The proof applies to every finite hypercube dimension, including zero. It refutes the finite-graph version as well as the unrestricted assertion.

**Attribution:** MSE 4653200 was answered negatively in March 2023 using \(K_{3,3}\). This independent formalization uses the smaller \(K_{2,3}\) counterexample.

**Main declarations:** `OMA.S_mse_4653200.k23_no_embedding` and `OMA.S_mse_4653200.finite_refutation`.

## 4. A continuous bijection can be neither open nor closed

Let \(X=\{0,1\}\) have the discrete topology and let the same underlying set \(Y\) have the indiscrete topology. The identity map \(f:X\to Y\) is bijective and continuous: the only open sets in \(Y\) are the empty set and the whole space, whose preimages are open.

The finite discrete space \(X\) is compact and Hausdorff. Its singleton \(\{0\}\) is both open and closed. Its image is neither open nor closed in \(Y\), because the only open and closed sets there are the empty set and \(Y\). Thus \(f\) is neither an open map nor a closed map.

The unrestricted target hypothesis matters. The formal statement uses genuine topological compactness and Hausdorff classes, and proves the negation of the full proposed universal statement.

**Attribution:** This example appears in Daniel Fischer's comment and Brian M. Scott's answer to MSE 457918 in 2013.

**Declarations:** `OMA.S_mse_457918.counterexample` and `OMA.S_mse_457918.main`.

## 5. An eventually prime-valued integer polynomial is constant

Suppose \(P\in\mathbb Z[X]\) and an integer \(M\) satisfy: \(P(n)\) is a positive prime whenever \(n\ge M\). Put \(q=P(M)\), a positive prime.

For every integer \(k\ge0\), polynomial congruence gives

$$
P(M+kq)\equiv P(M)=q\equiv0\pmod q.
$$

The value \(P(M+kq)\) is itself positive prime, so divisibility by the prime \(q\) forces \(P(M+kq)=q\). The arguments \(M+kq\) are all distinct because \(q>0\). Hence \(P-q\) has infinitely many roots and must be the zero polynomial. Thus \(P\) is the constant prime polynomial \(q\).

Conversely, every constant positive prime polynomial satisfies the hypothesis for every threshold \(M\). Both directions are formalized, with an arbitrary integer threshold.

**Attribution:** MSE 3886252 has a known answer by PAM1499 dated 29 October 2020. The formal proof uses congruence and infinitely many equal evaluations.

**Declarations:** `PrimePolynomial.solution` and `PrimePolynomial.characterization`.

## 6. The sum of the two radicals is irrational

Set \(r=\sqrt2+\sqrt3\). Since

$$
r(\sqrt3-\sqrt2)=3-2=1,
$$

we have \(r^{-1}=\sqrt3-\sqrt2\). If \(r\) were rational, its reciprocal would also be rational, and then

$$
\frac{r-r^{-1}}2=\sqrt2
$$

would be rational, contradicting the irrationality of \(\sqrt2\). The argument does not require a result about \(\sqrt6\).

**Attribution:** Barry Cipra's answer of 16 October 2017 to MSE 2475634. The only pre-existing irrationality fact used by this formal proof is Mathlib's `irrational_sqrt_two`.

**Main declaration:** `IrrationalRadicalSum.solution`.

## 7. Commuting nilpotents have nilpotent sum

Let \(a,b\) be commuting elements of a semiring, and suppose \(a^m=b^n=0\), with \(m,n>0\). Commutation permits the binomial expansion

$$
(a+b)^{m+n-1}=
\sum_{k=0}^{m+n-1}\binom{m+n-1}{k}a^k b^{m+n-1-k}.
$$

Every summand vanishes. If \(k\ge m\), then \(a^k=0\). Otherwise \(k\le m-1\), so \(m+n-1-k\ge n\), and the power of \(b\) vanishes. Hence \((a+b)^{m+n-1}=0\).

This proves the explicit bound in a possibly noncommutative semiring. Square matrices over any semiring form another semiring, so it immediately gives the requested matrix result. The nilpotence corollary also accommodates a trivial semiring by increasing arbitrary nilpotence witnesses to positive ones before applying the bound.

**Attribution:** The binomial argument is given by user1172706 in the answer of 13 May 2023 to MSE 4698370. The proof uses Mathlib's binomial expansion, but does not invoke its existing nilpotent-sum theorem.

**Declarations:** `CommutingNilpotents.power_bound`, `CommutingNilpotents.solution`, and `CommutingNilpotents.matrix_power_bound`.

## 8. IMO 2000, Problem 2

For positive \(a,b,c\) with \(abc=1\), prove

$$
\left(a-1+\frac1b\right)
\left(b-1+\frac1c\right)
\left(c-1+\frac1a\right)\le1.
$$

First, for nonnegative \(x,y,z\), symmetry allows us to suppose \(x\ge y\ge z\). The identity

$$
xyz-(x+y-z)(y+z-x)(z+x-y)
=(x-y)^2(x+y-z)+z(x-z)(y-z)
$$

has a nonnegative right side. Therefore the product of the three factors is at most \(xyz\) for every order of the variables. The Lean proof covers all six orders explicitly.

Substitute \(x=ab\), \(y=b\), \(z=1\). From \(abc=1\) we get \(c=1/(ab)\), and direct algebra gives

$$
ab^2\left(a-1+\frac1b\right)
\left(b-1+\frac1c\right)
\left(c-1+\frac1a\right)
=(ab+b-1)(b+1-ab)(1+ab-b)\le ab^2.
$$

Divide by the positive number \(ab^2\) to finish. The auxiliary inequality is Schur's degree-three inequality, proved here by the displayed identity.

**Source:** The official 41st IMO problem sheet, Problem 2.

**Main declaration:** `IMO2000P2.solution`.

## 9. A cyclic quotient by the center has order one

Suppose \(G/Z(G)\) is cyclic, generated by \(gZ(G)\). Any \(x,y\in G\) have expressions

$$
x=g^m z,\qquad y=g^n w,
$$

where \(m,n\) are integers and \(z,w\) are central. Moving the central factors and combining powers gives

$$
xy=g^{m+n}zw=g^{n+m}wz=yx.
$$

Thus \(G\) is abelian, so \(Z(G)=G\). The quotient has exactly one coset. No finiteness assumption on \(G\) is needed.

As a corollary, \(G/Z(G)\) cannot have prime cardinality: a group of prime order is cyclic, which would force its order to be one, a contradiction.

**Attribution and library reuse:** MSE 4200015 was answered by user1729 on 16 July 2021. The formal proof explicitly applies Mathlib's `isMulCommutative_of_isCyclic_quotient_center_self`, then derives the full center, a subsingleton quotient, and its exact cardinality. The prime-cardinality corollary additionally uses `isCyclic_of_prime_card`.

**Declarations:** `CyclicCenterQuotient.solution` and `CyclicCenterQuotient.not_prime_card`.

## 10. Finitely many proper subspaces cannot cover the space

Let \(V\) be a vector space over an infinite field \(K\). Induct on a finite family of proper subspaces. For the empty family, any vector suffices.

Suppose \(x\) avoids every subspace in the previous family, and add a proper subspace \(W\). If \(x\notin W\), it is already a suitable witness. Otherwise choose \(y\notin W\) and consider the affine line \(x+ty\), \(t\in K\).

For any previous subspace \(U\), at most one value of \(t\) can place \(x+ty\) in \(U\). Indeed, two distinct parameters \(t,u\) would imply \((t-u)y\in U\), hence \(y\in U\), and then \(x\in U\), a contradiction.

Exclude those finitely many exceptional parameters and also zero. Because the field is infinite, some parameter remains. The corresponding vector avoids all previous subspaces. It also avoids \(W\), since \(x\in W\), \(y\notin W\), and \(t\ne0\). This completes the induction.

The argument works in arbitrary dimension, and the formal theorem permits any finite index type, including an empty one.

**Attribution:** MO 26 asks this known question, with answers including Steve D's affine-line argument of 5 February 2010. The formal proof implements the finite-family induction independently; it does not invoke Mathlib's existing theorem with the final conclusion.

**Declarations:** `FiniteUnionSubspaces.solution` and `FiniteUnionSubspaces.not_cover`.

## Appendix: explicit base witnesses for Problem 2

The following sums use distinct members of \(1,3,6,10,15,21,28,36\). Their total is 120. Complementing any selected subset changes its sum \(m\) to \(120-m\); consequently the table also supplies all sums from 60 through 86.

| Sum | Distinct triangular-number summands |
|---:|---|
| 34 | 6 + 28 |
| 35 | 1 + 6 + 28 |
| 36 | 36 |
| 37 | 1 + 36 |
| 38 | 10 + 28 |
| 39 | 3 + 36 |
| 40 | 1 + 3 + 36 |
| 41 | 3 + 10 + 28 |
| 42 | 6 + 36 |
| 43 | 15 + 28 |
| 44 | 1 + 15 + 28 |
| 45 | 3 + 6 + 36 |
| 46 | 10 + 36 |
| 47 | 1 + 10 + 36 |
| 48 | 1 + 3 + 6 + 10 + 28 |
| 49 | 21 + 28 |
| 50 | 1 + 21 + 28 |
| 51 | 15 + 36 |
| 52 | 1 + 15 + 36 |
| 53 | 10 + 15 + 28 |
| 54 | 3 + 15 + 36 |
| 55 | 6 + 21 + 28 |
| 56 | 1 + 6 + 21 + 28 |
| 57 | 21 + 36 |
| 58 | 1 + 21 + 36 |
| 59 | 10 + 21 + 28 |
| 60 | 3 + 21 + 36 |

