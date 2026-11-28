# MO 412446: Boltzmann product inequality

Result: affirmative, with the complete exact target proved in Lean 4.33.1. This is a formalization of a known result, not a previously unknown theorem.

Sources read:
- Original question: https://mathoverflow.net/questions/412446
- Existing affirmative answer by Iosif Pinelis: https://mathoverflow.net/a/412458
- Live target brief: https://lefttosolve.com/p/mo-412446/agent.txt

The original question and Lean target agree: restrict the same energies and inverse-temperature parameter to a nonempty proper subset, renormalize, and compare the products of all probabilities. The proof permits every real beta and all real energy values.

Let w_i = exp(-beta E_i), Z = sum over all indices of w_i, and Z_S = sum over S of w_i. Positivity and properness give 0 < Z_S < Z. Thus each retained probability strictly increases, w_i/Z < w_i/Z_S. Every original probability lies in (0,1], so deleting factors outside S weakly increases its product. Multiplying the strict inequalities over the nonempty set S finishes the proof.

Files:
- `mo-412446.lean`: standalone, complete proof with narrow Mathlib imports and no placeholders.
- `statement-mo-412446.lean`: original upstream statement, unchanged (contains only the upstream theorem placeholder).
- `proof-mo-412446.lean`: submission using the required OMAStatements import and `type_of%` exact target.
- `ExactCheck.lean`: unchanged original statement body plus submission proof, with narrow imports to accommodate installed cache, followed by axiom audit.
- `verification.log`: standalone axiom audit.
- `exact-verification.log`: exact-target compilation and axiom audit. The only warning is the upstream statement placeholder; the solution does not depend on it.

Both audits report exactly propext, Classical.choice, Quot.sound. No sorryAx, extra axiom, unsafe code or native_decide is used. No desk lease acquired or GitHub publication performed by this worker.
