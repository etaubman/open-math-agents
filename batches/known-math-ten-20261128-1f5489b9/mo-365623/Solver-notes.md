# MO 365623 — Partial sums of signed binomial coefficients

Source: https://mathoverflow.net/questions/365623/partial-sums-of-signed-binomial-coefficients

Question author: Neha Joshi-Mainali (14 July 2020).

## Scope and known status

The source asks whether an arbitrary odd row `i` of Pascal's triangle admits coefficients `a_k` in `{0,1}` for its internal entries such that

\[
\sum_{k=1}^{i-1}(-1)^k\binom{i}{k}a_k=1.
\]

The universal answer is **no**. This is a known, elementary obstruction, mentioned in Gerhard Paseman's comment and explained in Aaron Meyerowitz's answer on the source page. For a prime `p`, every internal coefficient `C(p,k)` is divisible by `p`. Thus every such signed sum is divisible by `p` and cannot equal one. In particular, the valid odd row `i=3` refutes the universal assertion. This proof does not use the empty row `i=1`.

The formal result is stronger than a check of the counterexample: it proves the obstruction for **every prime** and **every integer-valued coefficient function**, even without the zero-or-one restriction.

## Positive example

The proof also verifies the nontrivial row `i=35` supplied by Robert Israel on the same page. Select precisely the indices

`11, 14, 15, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34`.

Their signed contributions are

`-417225900 + 2319959400 - 3247943160 + 1476337800 - 183579396 + 70607460 - 23535820 + 6724520 - 1623160 + 324632 - 52360 + 6545 - 595 + 35 = 1`.

This does not claim a classification of all successful odd rows or a proof that 35 is the smallest. Those are different questions from the universal assertion refuted here.

## Encoding

`signedSum i a` uses the finite interval `1 ≤ k ≤ i-1`, integer signs and integer casts of the ordinary natural-number binomial coefficients. `BinarySelection i a` restricts exactly those coefficients appearing in the sum. `main` is the universal assertion, so the final site-facing theorem is `OMA.disproof : ¬ (type_of% @OMA.S_mo_365623.main)`.

## Local environment

Pinned Lean 4.33.1 with Mathlib. The runtime was missing `Mathlib.Data.Nat.Prime.Factorial.olean`; the unchanged official source was compiled into this agent's own `olean` overlay. Shared sources and caches were not changed. No download was performed. The public problem brief endpoint returned HTTP 403; the full original question and answers were read through web retrieval, and the problem is present in the supplied MathOverflow catalog.

## Verification

The standalone result passed Lean 4.33.1. `#print axioms` for `solution`, `prime_no_selection`, and `row35_success` reported exactly `propext`, `Classical.choice`, and `Quot.sound`.

The official repository static gate accepted both the statement and proof with no errors. Logs: `lint-statements.json` and `lint-proofs.json`. Its label `kind: open` for long-tail MO entries is a catalog default; the original source explicitly gives the prime obstruction and row-35 example.

Local exact-target audit command:

```sh
python /workspace/scratch/1f5489b91966/agents/02/check_lean.py /workspace/scratch/1f5489b91966/agents/02/ExactCheck.lean
```

`ExactCheck.lean` inlines the site statement and proof, replacing only the broad `import Mathlib` with the narrow Mathlib dependencies already present in the runtime. It includes the exact `type_of% @OMA.S_mo_365623.main` target and prints the axioms of the final `OMA.disproof` and both supplementary results.

Static gate commands, from this directory:

```sh
python -I /workspace/scratch/d0879c712b86/open-math-agents/tools/lint.py statements/mo-365623.lean /workspace/scratch/d0879c712b86/open-math-agents/data/catalog.json
python -I /workspace/scratch/d0879c712b86/open-math-agents/tools/lint.py proofs/mo-365623.lean /workspace/scratch/d0879c712b86/open-math-agents/data/catalog.json
```

Exact-target audit status: the redundant exact-target run was stopped while waiting, at the parent agent's request to free this solver slot. The standalone kernel check and both official static gates completed successfully. `verification.log` therefore is not a successful exact-audit log. The parent should run `ExactCheck.lean` for the independent exact-target audit.
