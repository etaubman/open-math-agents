# mo-218348 — Complete verified counterexample

**Problem:** For a positive integer m, let n = φ(m). If p is prime and p ≡ 1 (mod m), choose any n−1 distinct elements of exact multiplicative order m in F_p. Must every coefficient, from degree 0 through degree n−1, of the product of their linear factors be nonzero?

**Answer:** No. This is known mathematics: Felipe Voloch gave a counterexample with p=211, m=105 in a comment on the original MathOverflow question in 2015. Our formalization gives a smaller independently found witness.

Source: https://mathoverflow.net/questions/218348

## Verified witness

Take p=67, m=33. Then φ(33)=20, and 67 ≡ 1 (mod 33). Choose these nineteen elements of F_67:

4, 10, 16, 17, 19, 21, 23, 26, 33, 35, 36, 39, 47, 49, 54, 55, 56, 60, 65.

Lean verifies that they are pairwise distinct and that each has multiplicative order exactly 33. It does this with the standard Mathlib `orderOf` definition and a kernel-checked finite power certificate, including every positive exponent below 33.

The product of the nineteen factors X−a is a monic polynomial of degree nineteen. Its coefficients in increasing degree order, reduced modulo 67, are:

11, 2, 45, 52, 20, 48, 19, 48, 8, 57, 32, 61, 66, **0**, 11, 13, 47, 30, 5, 1.

In particular, its coefficient of X^13 vanishes. The Lean proof expands the exact product by the `ring_nf` tactic and then checks that the integer coefficient 39,599,361,698,410 is divisible by 67. This is a full counterexample to the universal proposition, preserving the prime condition, congruence, exact multiplicative orders, number of selected roots, distinctness, and coefficient index range.

## Files and verification

- `statement-mo-218348.lean`: faithful portal statement, with its one required unproved `main` declaration.
- `proof-mo-218348.lean`: submission-ready disproof against `type_of% @OMA.S_mo_218348.main`.
- `Standalone.lean`: complete independent proof with no unfinished declarations.
- `ExactCheck.lean`: statement and exact target proof combined, followed by an axiom audit.
- `exact-check.log`: successful final compiler output.
- `verification.json`: result, compiler command, standard axiom list, and SHA-256 hashes.
- `witness.json`: machine-readable witness and coefficient data.

Final exact-target check exited 0 with Lean 4.33.1. The disproof depends only on `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, added axiom, `native_decide`, or weakened target occurs in the proof. The fixture's warning about `main` is expected: the original proposed assertion is false and is included only to pin the exact disproof target by its type.

No external submission has been made by this agent. Publication and independent review remain with the parent agent.
