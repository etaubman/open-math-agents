# MO 258600 — Surjections on general linear groups

## Result

A surjective homomorphism of unital rings need not induce a surjection on GLₙ, even for n = 2 and commutative rings.

Let f: Z → Z/5Z be reduction modulo 5. This ring map is surjective. The diagonal matrix U = diag(2, 1) is invertible over Z/5Z, with inverse diag(3, 1). If an invertible integer matrix M mapped to U, then det(M) would be a unit in Z, hence 1 or −1. Determinants commute with entrywise application of a ring homomorphism, so det(U) would be 1 or 4 modulo 5. Its actual determinant is 2, a contradiction.

Lean checks the two inverse identities for U, the surjectivity of f, the determinant calculation, and the impossibility of every proposed lift.

## A sufficient condition

If f: A → B has a ring-homomorphic section s: B → A satisfying f ∘ s = id, then every induced GLₙ map is surjective. For a unit matrix U over B, entrywise application of s supplies a unit matrix over A, and entrywise application of f returns U. This theorem is also proved and audited, for possibly noncommutative rings and every natural n.

## Source and target fidelity

Original question: https://mathoverflow.net/questions/258600/inducing-surjections-on-gl-n

The determinant obstruction is established in the original discussion. This is known mathematics, not an open-conjecture result, and is unrelated to OEIS.

The existing statement PR is https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14805, at head 149a9d6bfdb94157562a3d37e5dd68ce7ab7d437. It was open and unmerged when read. The local statement fixture preserves its glMap definition and main theorem type exactly; it narrows imports and rewrites documentation. No competing statement submission was made.

The quantified assertion includes all unital rings, including noncommutative rings, all surjective ring homomorphisms, and every n > 1. The counterexample refutes this full assertion by specializing to Z, Z/5Z and n = 2.

## Files and checking

- Standalone.lean: complete proof, no placeholders or audit commands.
- Audit.lean: standalone proof with axiom audits.
- statement-mo-258600.lean: exact pending-PR target fixture, with its required single placeholder in main.
- proof-mo-258600.lean: exact type_of% disproof adapter.
- ExactCheck.lean: inlined fixture and actual adapter, followed by axiom audits.
- verification.json: successful compiler results, static gates and SHA-256 hashes.
- provenance.json: source and pending-statement metadata.

Run from the prepared environment:

```sh
python /workspace/scratch/1f5489b91966/check_fast.py -j8 /workspace/scratch/1f5489b91966/agents/09/ExactCheck.lean
```

The standalone and exact-target audits both exited 0. Both OMA.disproof and OMA.MO258600Proof.surjective_of_section use only propext, Classical.choice and Quot.sound. The main placeholder's expected warning does not enter the disproof's axiom dependencies. The actual proof contains no sorry, admit, added axiom or native_decide.

Lean 4.33.1; formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. No private compiled-module overlay or shared runtime modification was needed. No external publication was made.
