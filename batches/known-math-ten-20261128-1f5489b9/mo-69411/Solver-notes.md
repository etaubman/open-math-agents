# mo-69411 — Explicit upper bound on real parts of polynomial roots

Source: https://mathoverflow.net/questions/69411/bound-on-the-real-part-of-roots-of-a-polynomial

The source asks for a coefficient-based bound on the real parts of all roots of an arbitrary real polynomial. The answer is the classical Cauchy bound. If

\[
p(X)=a_nX^n+\cdots+a_0,\quad a_n\ne0,
\]

set

\[
t^*=1+\frac{\max_{0\le i<n}|a_i|}{|a_n|}.
\]

For every complex root z, Cauchy's root bound gives |z|<t*, and Re(z)≤|z|. Hence Re(z)<t*, which implies the requested Re(z)≤t*.

The maximum over the empty set is defined to be 0, so nonzero constant polynomials are covered vacuously. The zero polynomial is excluded because every complex number is a root and no finite upper bound exists.

## Formal scope

The statement quantifies over every nonzero polynomial with real coefficients and every complex root. It introduces an explicit finite maximum over the polynomial's coefficients, divided by the absolute value of its leading coefficient. The degree is unrestricted. It does not assume a pre-existing root bound or import the target theorem as a premise.

## Verification approach

The proof uses the existing Mathlib theorem `Polynomial.IsRoot.norm_lt_cauchyBound`, maps the real polynomial into the complex field, and applies `Complex.re_le_norm`. The coefficient bounds of the original polynomial and the mapped polynomial agree because the real-to-complex map preserves norms and degree.

The local runtime omitted compiled copies of two official Mathlib modules (`Algebra.Order.Field.GeomSum` and `Analysis.Polynomial.CauchyBound`). Their unchanged pinned source files are compiled in an agent-local overlay. The shared runtime is not changed. This is ordinary compilation of known Mathlib proofs, not introduction of new axioms.
