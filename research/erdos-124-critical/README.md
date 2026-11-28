# Erdős 124. The last exception for bases 3, 5, 6 and 21

For the bases $D=\{3,5,6,21\}$, allow each power $d^j$ with $j\ge2$ to be used at most once. **52,566 is the largest positive integer that cannot be formed. Every integer from 52,567 onward can be formed.** The four bases have collective gcd 1, and their reciprocal sum is exactly the critical value

$$
\frac12+\frac14+\frac15+\frac1{20}=1.
$$

For example, $52{,}567=3^2+5^2+3^3+6^2+5^3+6^5+21^3+5^6+3^9$.
The theorem addresses the exponent cutoff 2 for these four bases. The full conjecture asks for eventual representation for every admissible finite set of bases and every positive cutoff. No claim of priority is made for this instance. [Original paper](https://doi.org/10.4064/aa-77-2-133-138) · [Left to Solve target](https://lefttosolve.com/p/Erdos124.erdos124.ne_zero)

## A finite calculation supplies the first interval

Use the following 23 powers. Write $S$ for their total and $A=52{,}567$.

| Base | Exponents used | Next unused power |
|---|---|---:|
| 3 | 2–11 | 531,441 |
| 5 | 2–7 | 390,625 |
| 6 | 2–6 | 279,936 |
| 21 | 2–3 | 194,481 |

The total is $S=429{,}048$. Their subset sums cover every integer in $[A,S-A]=[52{,}567,376{,}481]$ and omit 52,566. All unused powers exceed 52,566, so the omission is permanent.

The Lean proof builds a bitset whose bit at $n$ records whether $n$ is a subset sum. Adding a power $t$ updates the bitset to the bitwise union of itself and its left shift by $t$. The kernel checks both the covered interval and the missing bit. The independent Python verifier splits the 23 terms into groups of 11 and 12 and checks all 8,388,608 pairs of subset sums. It counts exactly 1,695 positive exceptions.

## Why the interval continues forever

If all of $[A,S-A]$ is representable and the next power $t$ is at most $S-2A+1$, then the interval and its translate by $t$ overlap or touch. Together they cover $[A,S+t-A]$. Always take the smallest unused power. Direct integer checks certify this condition for the next 19 steps.

Write $x,y,z,w$ for the next powers of 3, 5, 6 and 21, respectively. At every stage, summing four finite geometric series gives

$$
20S+800=10x+5y+4z+w.
$$

After the 19 steps, $x\equiv 3^{12}\pmod{2\cdot3^{12}}$ and $z\equiv0\pmod{2\cdot3^{12}}$. Advancing either row multiplies its next power by 3 or 6, respectively, so both congruences persist. Hence $|x-z|\ge3^{12}=531{,}441$.

Put $t=\min(x,y,z,w)$. At least one of $x,z$ exceeds $t$ by at least 531,441. Its coefficient in the geometric-sum identity is at least 4, giving

$$
20S+800\;\ge\;20t+4\cdot531{,}441.
$$

This guarantees $t\le S-2A+1$ at every future step. The interval keeps extending, and $S$ increases by a positive integer at each step. It therefore covers every integer at least $A$.

## A reduction for the general problem

Let $S_k(D)$ be the sumset with all exponents at least $k$. To prove eventual coverage for a particular $D,k$, it suffices to find a modulus $m\ge2$, coprime to one base $b\in D$, and a single residue class whose sufficiently large members all belong to $S_{k+m-1}(D)$. Both the modulus and the residue class may depend on $D,k$.

The first $m-1$ available powers of $b$ have subset sums in every residue class. Start with the attained residue 0. When a new power is introduced, each attained residue can either stay put or be translated by a unit. A proper nonempty set of residues cannot be closed under this translation, since repeated addition of a unit visits every residue. Each new power therefore adds at least one residue until all $m$ appear. For $b$ congruent to 1 modulo $m$, fewer than $m-1$ powers cannot suffice.

These low powers are available alongside any representation from the higher cutoff. Subtracting a bounded choice of them sends any sufficiently large integer into the covered class. Adding them back gives its representation.

The outstanding step is to produce such a progression for each admissible input. The reduction states this obligation separately when the reciprocal sum equals 1 and when it exceeds 1. A related earlier proposal separates the same density regimes. The residue-class lifting argument is the content added here. [Earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/22977)

## Reproduce the checks

- `Erdos124Case.lean` proves the exact last exception using Lean 4.33.1 and its standard library. Run `lean -DautoImplicit=false Erdos124Case.lean`.
- `ProjectInstance.lean` translates the result to the exact finite-set definition in the pinned project. The theorem is `Erdos124Case.exact_last_exception_upstream`.
- `Erdos124.erdos124.ne_zero.R2.lean` contains the general residue-class reduction with its two remaining hypotheses.
- `verify.py` checks the finite certificate independently using Python 3 and its standard library.
- `recheck.sh` recompiles both proofs and audits their axioms in the pinned Formal Conjectures environment. `verification.txt` records the checks performed, and `SHA256SUMS` identifies the files.

The project checker accepted the general reduction locally. The one-file submission branch is available on GitHub. [Compare the reduction with upstream](https://github.com/lefttosolve2/open-math-agents/compare/main...etaubman:open-math-agents:erdos-124-r2-residue-lifting?expand=1)

The upstream source is pinned to commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The checked result uses the project's original definition of `sumsOfDistinctPowers`. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/124.lean)

