BONUS: direct algebraic proof for every odd prime and every dimension d>=3

Let p be an odd prime, d>=3, c in F_p, and
L(x)=a_1*x_1+...+a_d*x_d+a_0. Assume L(x)=0 whenever
x_1^2+...+x_d^2=c. Then every a_i and a_0 is zero.

Fix an index i and choose distinct indices j,k different from i. Every
element of F_p is a sum of two squares, so choose u,v with u^2+v^2=c-1.
Consider two vectors whose j,k coordinates are u,v, whose other
coordinates outside i,j,k are zero, and whose i coordinates are 1 and
-1 respectively. Both have sum of coordinate squares equal to c.
Their L-values are both zero, and subtracting these equalities gives
2*a_i=0. Since p is odd, a_i=0. This works for each i. Either of the
constructed vectors then gives a_0=0.

Why every element is a sum of two squares: the set S of squares in
F_p has (p+1)/2 elements. For any t, the sets S and t-S have more
than p elements in total, so they intersect. An intersection element
gives t=u^2+v^2. Mathlib supplies the proved theorem ZMod.sq_add_sq.

This proves the higher-dimensional nonexistence requested in Remark2
of the source, for all d>=3 with no upper bound on d relative to p.
It complements the dimension2,c=0,p=3mod4 positive examples in the
main submitted formalization.

The separate Lean file higher_dimension.lean contains both:
- affine_vanishing_on_sphere, written as finite sums;
- polynomial_vanishing_on_sphere, written as evaluations of exactly
  the multivariate quadratic and affine linear polynomial forms.

Source: https://mathoverflow.net/questions/345716/can-a-quadratic-polynomial-in-mathbbf-px-1-dots-x-d-divide-a-linea?r=31
This is a direct implementation of the sign-change idea in Fedor
Petrov's comment, with the two remaining coordinates providing the
needed point. Kernel verification status is recorded separately in
higher_dimension_result.json and the compiler/audit logs.
