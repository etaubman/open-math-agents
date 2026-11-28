# Source-to-target semantic review: ten non-OEIS results

## Overall verdict

**All ten supplied targets faithfully address their corresponding mathematical source questions, subject to the scope qualifications below.** No weakened quantifier, added hypothesis, degenerate-witness exploit, or changed definition was found that invalidates the counted answer. All ten original statement snapshots are byte-for-byte identical to the supplied repository statements.

This review compares the source questions and relevant comments/answers with the Lean declarations and explanations. It is separate from the coordinator’s independent compilation and axiom audit. The reviewer authored mo-473367, so that entry is a source-consistency review rather than an independent second-author proof review. The other nine entries were reviewed independently of their authors. The mathematical work formalizes known answers or arguments; no new-discovery or first-upstream-solution claim follows from this review.

At review time, the final proof packaging for agents 09 and 10 was still in progress. Their source-to-statement translations pass this review; their eventual completion must be determined by the coordinator’s separate compiler checks.

## Per-problem findings

| ID | Verdict | Source-to-target assessment and mandatory qualification |
|---|---|---|
| [mo-322037](https://mathoverflow.net/questions/322037/a-nice-but-non-definite-quadratic-programme) | Pass | The source asks whether the uniform point minimizes the stated cyclic quadratic form on the whole nonnegative unit simplex for every `n ≥ k > 0`. The formal quantifiers, cyclic indexing, and simplex constraints match. The five-coordinate witness has `k=4` and satisfies all hypotheses. This refutes the universal minimizer claim; it does not classify all minimizing vectors or all pairs `(n,k)`. The witness already appears in Ron P’s source comment. |
| [mo-270743](https://mathoverflow.net/questions/270743) | Pass | The source fixes an approximation obtained by retaining selected rows unchanged and zeroing the others. The target correctly minimizes squared Frobenius error over all index sets of size `s`, preserving `n<m` and covering `s≤n`, ties, and zero rows. It is not a low-rank approximation theorem or a theorem about an arbitrary sparsity pattern. The separate question about notation in Smola’s paper is editorial and is not covered by the mathematical target. |
| [mo-171478](https://mathoverflow.net/questions/171478) | Pass; intent explicitly clarified in source | The existential target asks for a continuous monotone operator, bounded on bounded sets, which is noncoercive and nonsurjective. This exactly matches the asker’s clarification in comment **431410**, quoted below. The clipped real function additionally is globally bounded and nonconstant. State the result as “coercivity cannot simply be omitted from the general surjectivity theorem.” Do not claim that every surjective monotone operator must be coercive or that every noncoercive operator is nonsurjective. |
| [mo-236533](https://mathoverflow.net/questions/236533) | Pass | The target asks for a nonnegative real right factor with unit row sums, equal diagonal entries of `AX`, and diagonal domination. Equal diagonals make the formal rowwise inequality equivalent to the source’s comparison with every matrix entry. The source explicitly permits equality, so the uniform factor `Xᵢⱼ=1/n` is a valid full answer. It proves existence, not uniqueness or strict diagonal domination. |
| [mo-219776](https://mathoverflow.net/questions/219776/cauchy-like-functional-equation-fhyxy-gyfxfy) | Pass | The target asks whether every admissible `f` is linear when `h` is not identically one. The proposed functions satisfy the identity for every real pair, so the interval-domain guard introduces no weakness in the counterexample. The standalone development also proves strict monotonicity on `[0,1]`, covering either reading of “monotone increasing.” This disproves uniqueness of linear solutions; it does not classify all solutions for every prescribed `h`. The exact polynomial example is already in mike’s answer 220432. |
| [mo-315628](https://mathoverflow.net/questions/315628) | Pass | Every finite Bernoulli vector has a joint mass function on Boolean vectors. Thus the formal finite-law representation preserves the source’s full setting, including exchangeability under all permutations and an almost-sure bound on the number of successes. The displayed law has strictly positive covariance, refuting either strict-negative or nonpositive readings. The bound is “at most two successes,” not a fixed success count; the distinction is essential and matches the source. |
| [mo-128018](https://mathoverflow.net/questions/128018) | Pass | The source explicitly uses the least positive integer multiple of the monic rational polynomial gcd. The definitions preserve that normalization. No assumption that the evaluation point is an integer occurs in the question, so `x=1/2` is admissible. The final pair `P=2X`, `Q=2X²+X` has `D=X`, even under the usual primitive integer-gcd convention, so the counterexample does not rely on a normalization loophole. Failure of integrality refutes the requested conjunction with integer divisibility. |
| [mo-473367](https://mathoverflow.net/questions/473367/positive-semidefiniteness-of-laplacian-of-signed-graph) | Pass under the standard Laplacian convention | The target correctly models an undirected signed complete graph without loops, complementary cuts, and `L=D−A` with row-sum degree. The source’s `j≠1` in the degree formula is an apparent index typo; its answer’s displayed matrix also has sign inconsistencies. The proof computes the standard `D−A` directly and satisfies every formal hypothesis. Describe it as a counterexample for the standard signed Laplacian; do not reproduce the source’s erroneous displayed matrix. The supplementary indicator-vector explanation is mathematical exposition; the formal theorem proves the complete counterexample. |
| [mo-171753](https://mathoverflow.net/questions/171753) | Pass; proof completion checked separately | The finite ground set matches the source’s `n` Boolean variables. Each clause contains a finite set of positive literals and at most one negative literal, exactly the co-Horn convention. The target proves the requested representation of every union-closed family by the full satisfying-assignment set. Standard empty conjunction/clause conventions handle the full powerset/empty family; the source explicitly allows tautological clauses for the full powerset. No claim of polynomial-size representation or resolution of Frankl’s union-closed-sets conjecture should be made. |
| [mo-211562](https://mathoverflow.net/questions/211562) | Pass; proof completion checked separately | The source explicitly asks about first-order definability **without parameters** in the abstract group. The target’s pure group language has only identity, inverse, and multiplication, with one free element variable and no named arbitrary elements. The conclusion “characteristic and hence normal” is a valid strengthening of the question’s normality claim. It does not cover definitions using parameters, extra ambient structure, a specified group action, or every informal meaning of “no arbitrary choices”; nor does it attempt the source’s broader survey request for all stronger meta-theorems. |

## Minty clarification: why the exact target answers the intended question

The title and initial wording admit two readings:

1. Can coercivity simply be deleted from the stated general surjectivity theorem?
2. Is coercivity necessary for every individual surjective monotone operator?

These are different questions. The source removes the ambiguity: [Erfan Salavati’s comment 431410](https://mathoverflow.net/questions/171478#comment431410_171478) states:

> My question was that does there exist a non-coercive monotone function which is not surjective

The same comment gives `exp(x)` as an elementary example. The batch’s clipped map answers this clarified existential question and satisfies the additional boundedness requirements. Therefore no supplementary surjective/noncoercive example is required to count the supplied problem as answered. A 90-degree rotation would illustrate the other reading, but is outside the current counted target and was not part of this review’s proof work.

The retrieved comments are saved in `research/semantic_minty_comments.json`. The original quadratic-form question retrieved for this review is in `research/semantic_quadratic_question.json`. Other source evidence is in the respective agent directories’ question, answer, and comment JSON snapshots.

## Reporting requirements

- Count only completed, independently compiler-checked exact targets; this semantic review itself establishes no compiler verdict or upstream acceptance.
- Describe the batch as ten formal mathematical solutions, including constructions and counterexamples. These are not ten newly solved research conjectures.
- Preserve the Minty, sparse-row, co-Horn, and parameter-free-definability qualifications above in concise form when summarizing those results.
- Separate local formal verification from external submission, merge, and leaderboard status.

No proof file was changed during this review.
