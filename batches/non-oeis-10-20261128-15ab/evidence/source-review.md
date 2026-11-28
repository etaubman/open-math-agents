# Source and scope review

A worker other than the original problem solvers performed a read-only review of all ten constructions and their source scope on 28 November 2026. The review found ten distinct non-OEIS identifiers and no material mismatch between the intended source questions and the formal results.

Specific scope checks:

- MO 359937 uses the question's second edit, including both cubic identities and irreducibility under independently permuted row and column blocks.
- MO 412446 retains the same energies and inverse temperature while passing to a nonempty proper subset.
- MSE 3679252 is valid in an arbitrary topological space.
- MO 315934 concerns a functor to sets and does not assume torsion elements form a subgroup.
- MO 424348 retains every genericity and projection-incidence hypothesis.
- MO 260186 permits the continuous observable to vary. The proof verifies its integrability and the stated expectations and variances.
- MO 298064 has no restriction excluding characteristic two, so the field with two elements is a valid counterexample.
- MO 328122 requires the distributive identity only on triples of generators. An independent finite-table check confirmed the lattice laws, all 64 generator triples, generation of all sixteen elements, and failure at the chosen triple. This numerical cross-check is additional evidence; it does not replace Lean's audit.
- MO 143188 asks a global-homeomorphism question and later raises a local-chart motivation. The main submission handles the exact global target, while the separate companion proves the local strengthening.

The coordinating agent also checked the external proof submissions. All ten problems have earlier external proof PRs that were open and unmerged at the recorded check. The README and upstream status record preserve this distinction from the independently checked proofs in this batch.
