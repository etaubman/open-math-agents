# Semantic review of ten non-OEIS results

This review compared the actual source questions with all ten formal targets. No mathematical mistranslation requiring a change was found in the reviewed statements. The principal qualifications concern interpretation and the scope of public result descriptions. This was a source-to-statement review; it did not repeat kernel checks.

## Result labels and qualifications

| Problem and source | Accurate result label | Qualification |
|---|---|---|
| [mo-245620](https://mathoverflow.net/questions/245620/is-this-extension-of-hoeffdings-inequality-known) | Counterexample to the displayed strict confidence bound | A constant variable at the lower endpoint makes the strict event `0 > 0`. This does not refute the version with a non-strict comparison, ordinary Hoeffding's inequality, or answer the historical attribution question. |
| [mse-2360165](https://math.stackexchange.com/questions/2360165/euler-totient-of-numbers-between-twin-primes) | The stated totient liminf inequality holds; the liminf is infinity | The source explicitly defines liminf by taking the tail cutoff to infinity. The result holds for every lambda and establishes no special property of numbers between twin primes. It does not compare the fixed totient with every individual later totient value. |
| [mo-295663](https://mathoverflow.net/questions/295663/representable-integer-matrices) | Equal total sums exactly characterize representable integer row and column margins | This is the full equivalence, including the empty dimension. |
| [mo-406611](https://mathoverflow.net/questions/406611/when-is-i-x-top-circ-x-0) | Triangularity is not necessary for the inverse–Hadamard condition, even after simultaneous permutation | The five-cycle refutes the proposed necessary condition and its permutation-invariant refinement. The result does not classify every matrix satisfying the condition. |
| [mo-350765](https://mathoverflow.net/questions/350765/how-close-are-inverses-of-sub-matrices-of-positive-definite-matrices) | No universal matrix-independent constant controls the proposed inverse-submatrix difference | The formalization makes the constant uniform over matrices and subsets as well as dimension. The source explicitly says only that constants do not depend on the dimension. Keep this interpretation explicit; estimates with conditioning or other matrix-dependent quantities are different claims. |
| [mo-88509](https://mathoverflow.net/questions/88509/minimum-rank-of-a-general-matrix) | Minimum rank is half the dimension in even dimension; odd dimension is impossible, over fields of characteristic different from two | The source does not specify a coefficient field. The formal theorem covers every field in which two is nonzero, including the real and complex fields. Do not omit the parity condition or claim a characteristic-two result. |
| [mo-351449](https://mathoverflow.net/questions/351449/case-of-equality-in-entrywise-spectral-radius-bound) | Equality of spectral radii does not force a common scalar phase, even for strictly positive comparison matrices | This answers the proposed necessary-condition question, including the natural irreducibility concern. It does not provide a full classification of equality cases. |
| [mo-291544](https://mathoverflow.net/questions/291544/strange-determinant-inequality-detc-xa-detc-xa-le-det-c2) | The stated three-by-three determinant inequality holds for real matrices | This is the full displayed inequality under its natural real-matrix interpretation. Renaming the source's arbitrary matrix in the formal statement does not change the claim. |
| [mo-233336](https://mathoverflow.net/questions/233336/bounds-for-an-egyptian-fraction-inequality) | No finite denominator bound exists in general under the stated interval constraints | The counterexample fixes the length at two, the endpoints at two and one, and the first denominator at one, while the second denominator is unbounded. The additional positive-residual estimate is conditional; sharpness does not mean attainment for every fixed set of parameters. |
| [mo-335144](https://mathoverflow.net/questions/335144/an-inequality-regarding-centered-bernoulli-random-variables) | No proposed centered-product bound holds for dependent identically distributed Bernoulli variables | The target places the constant after the number of variables and before the joint distribution. The explicit triple excludes every finite positive constant even for that one distribution. James Martin's source comment already describes the counterexample mechanism and is credited. |

## Key interpretation points

### Uniformity in mo-350765

The source says that the implicit constants are independent of the dimension. The formal target takes the natural unrestricted uniform-bound interpretation: one positive constant must work for all dimensions, positive definite matrices, and principal subsets.

The two-by-two family refutes that interpretation with dimension fixed: the ratio between the two sides before multiplication by the proposed constant is unbounded. It does not rule out estimates involving specified condition numbers or other matrix-dependent quantities. The statement header and accompanying result explanation make this choice explicit.

### Conjectures within broader classification questions

The sources for mo-406611 and mo-351449 ask broader questions and also propose explicit necessary conditions. The formal targets accurately isolate those proposed conditions, and the counterexamples refute them.

For mo-406611, the five-cycle also refutes triangularity after every simultaneous permutation. It does not contradict the source's discussion under the extra assumption that spectral radius is below one: the witness has the all-ones eigenvector with eigenvalue two.

For mo-351449, the comparison matrix is strictly positive, so reducibility does not explain the failure. The counterexample preserves both entrywise absolute values and the spectrum while admitting no common scalar multiplier. Neither result should be labeled a complete classification.

### Literal readings in mo-245620 and mse-2360165

The confidence-bound source really uses a strict comparison. Its boundary counterexample is faithful, but the strictness qualification must remain visible.

The totient source really defines liminf by sending the lower cutoff to infinity. Extended natural numbers correctly represent its infinite value. The proof does not establish the stronger comparison with every later individual totient, and its twin-prime hypotheses are unnecessary for the displayed liminf conclusion.

### Remaining conventions

For mo-88509, nonsingularity of the antisymmetric part `(A - A.transpose) / 2` is equivalent to the formal determinant condition when the field has characteristic different from two. The theorem provides both the lower bound and witnesses attaining it in every even dimension.

For mo-233336, the positive-denominator convention is explicit. The counterexample uses positive integers, so it remains valid under this stronger restriction. A natural-number bound is equivalent to a finite real bound for these integer denominators. The conditional residual estimate uses the correct zero-based tail count.

For mo-335144, measurability, almost-sure support on zero and one, and a common probability of one express identical Bernoulli marginal laws. No independence assumption is introduced. The finite products are bounded and therefore integrable on the probability space. The source's comment 837278 by James Martin was read and its attribution verified.

## Reporting scope

Once the individual validation results are complete, an accurate batch description is: **Ten Lean-checked results addressing ten non-OEIS questions: constructive proofs, sharp rank bounds, and explicit counterexamples.**

The batch should not be described as ten new research breakthroughs or ten complete classifications. The source-specific labels above state what each result establishes.
