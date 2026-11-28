# MO 298064 — verified disproof

The original question asks whether, over any finite field, symmetric matrices of fixed size and rank with trace zero outnumber those with any given nonzero trace. No odd-characteristic or minimum-dimension hypothesis is present.

Use size two, rank one, over the field with two elements. The two diagonal matrices diag(1,0) and diag(0,1) are distinct, symmetric, rank one, and trace one. Any symmetric rank-one matrix of trace zero must be the all-ones matrix. Therefore the trace-one family has at least two elements while the trace-zero family has at most one, contradicting the proposed inequality.

The proof classifies the trace-zero family using symmetry, the trace equation, and determinant zero (nonzero determinant would force rank two). It then checks the four entries over F_2 and excludes the zero matrix using its rank. No native computation, added axiom, or proof placeholder occurs in the solution.

## Verification

Pinned Lean 4.33.1, `-j1 -DautoImplicit=false`, accepted ExactCheck.lean. The exact `type_of%` target is the negation of the original declaration. Its only axioms are propext, Classical.choice, and Quot.sound. The only compiler warning is the original target theorem's intentional placeholder; the solution does not depend on it. The unchanged official static linter also accepted the submission file.

The complete standalone file contains the same definitions and helper proof, with no target placeholder. Audit.lean is supplied for standalone axiom inspection. The final exact-target check is the authoritative recorded check.

## Provenance and status

Original source: https://mathoverflow.net/questions/298064/trace-of-symmetric-matrices-in-fixed-rank

Retrieved by web search on 2026-11-28; source reference turn180571406search0. The StackExchange API was rate-limited, so no further API retries were made.

Existing proof PR https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10106 is open and unmerged and uses a size-one example. This independently written proof gives a size-two example. It should be included in the user's bundle without another duplicate upstream PR. No novelty or first-submission claim is made.
