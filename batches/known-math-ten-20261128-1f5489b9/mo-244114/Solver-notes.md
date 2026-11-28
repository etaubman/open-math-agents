# mo-244114 — Criterion for a polynomial ideal to be radical

**Resolution: the proposed criterion is false.** This is settled mathematics; Jason Starr gave a counterexample in July 2016.

Source: <https://mathoverflow.net/questions/244114/criterion-for-a-polynomial-ideal-to-be-radical>

## Exact scope of the formal statement

The Lean statement quantifies over every algebraically closed field `K`, every integer `n >= 2`, and every ideal `I` in `MvPolynomial (Fin n) K`. For every coordinate `i` and every assignment `a : Fin n -> K`, it maps `I` into `Polynomial K` by sending the chosen variable to `X` and every other variable `j` to the constant `a j`. It asks whether radicality of all these images implies radicality of `I`.

The value `a i` is ignored, so this represents precisely the source's assignments to all coordinates except `i`. The proof refutes the whole universal assertion, rather than merely verifying a special positive case.

## Counterexample and proof

Over any field `K`, let `D = DualNumber K`. It contains an element `epsilon` with `epsilon^2 = 0` and `epsilon != 0`. Define

\[
\phi:K[x,y]\longrightarrow D,\qquad x\mapsto\varepsilon,\quad y\mapsto\varepsilon,
\qquad I=\ker\phi.
\]

This kernel is a concrete construction of the same thickened diagonal point used in the established counterexample. The Lean proof uses the kernel definition directly and does not assume a presentation by generators.

The ideal is not radical: `x^2` belongs to `I`, but `x` does not, since its image is the nonzero element `epsilon`.

Now keep either coordinate and specialize the other to `a`.

* If `a != 0`, the image ideal contains the nonzero constant `a^2`, because the square of the other coordinate belongs to `I`. That constant is a unit in `K[X]`, so the image ideal is the whole ring and is radical.
* If `a = 0`, the image ideal is the kernel of evaluation at zero, namely `(X)`. The element `x-y` gives `X` or `-X` in the image, while composing the specialization with evaluation at zero agrees with the constant-component map of the dual numbers. Thus every image polynomial has zero constant coefficient. The kernel of evaluation into a field is radical.

Both cases are proved for both choices of coordinate and every `a`. The counterexample field used to refute the source's algebraically closed criterion is `AlgebraicClosure Q`. The construction and section proofs themselves hold over every field.

## Files

* `Standalone.lean`: complete disproof, with no holes or additional axioms.
* `Audit.lean`: the same formal proof with an axiom report command.
* `statement-mo-244114.lean` / `statements/mo-244114.lean`: source statement in the required statement-submission format; its only `sorry` is the mandated body of `main`.
* `proof-mo-244114.lean` / `proofs/mo-244114.lean`: exact adapter ending in `OMA.disproof : not (type_of% @OMA.S_mo_244114.main)`.
* `ExactCheck.lean`: statement and actual adapter inlined, with the final proof's axiom audit.
* `check.py`: direct local compiler wrapper with private Mathlib cache overlay.
* `verification.log`, `lint-statements.json`, `lint-proofs.json`, `metadata.json`: validation records.

## Verification

The complete standalone audit passed Lean 4.33.1 with exit code zero:

```text
'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The exact `type_of%` adapter also passed compilation with exit code zero and the same three-axiom report. Its statement-only `sorry` did not appear in the disproof dependency audit. Both official static gates passed with `ok: true` and no errors. The checker labels expanded MathOverflow targets as `open` in its generic catalog metadata; this source question has a known counterexample and is not an unresolved conjecture.

The runtime uses formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The unchanged official modules `Mathlib.Algebra.TrivSqZeroExt.Basic` and `Mathlib.Algebra.DualNumber` were compiled into an isolated overlay because their cached objects were absent. Shared runtime files were not modified.

Recheck the exact adapter locally:

```sh
python /workspace/scratch/1f5489b91966/agents/04/check.py \
  /workspace/scratch/1f5489b91966/agents/04/ExactCheck.lean
```

The statement's placeholder is used only through `type_of%`; it is not a hypothesis of the proof. The proof contains no `sorry`, `admit`, declared `axiom`, or `native_decide`.

No external submission or lease was made by this solver. Parent coordination handles publication and any upstream workflow.
