# Lean 4 port (in progress)

This directory is a port of [`../coq`](../coq) to Lean 4 and Mathlib, pinned to Mathlib `v4.37.1`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build           # prints `#print axioms` for the top theorems
```

## Status

| Lean file | Coq source | State |
|---|---|---|
| `Snitch/Model.lean` | `Model.v` | done |
| `Snitch/Geometry.lean` | `Geometry.v` lines 1–127 | done; straight-run invariants (`rho` … `inverse_strict`) still to port |
| `Snitch/Uniqueness.lean` | `Uniqueness.v` | done |
| `Snitch/Statements.lean` | `Main.v`, `Consequences.v`, `Capture.v`, `Directions.v` | statements ported; `exact_by`, `ForcedBy` and `witness_forces_contact` fully proved; `smooth_curves` and `all_directions` are `sorry` |

Results of `lake build`:

```
'Snitch.exact_by' depends on axioms: [propext, Classical.choice, Quot.sound]
'Snitch.witness_forces_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Snitch.exact_capture' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

Once the remaining files are ported, `exact_capture` should depend only on `propext`, `Classical.choice` and `Quot.sound`. Those three cover the four Coq axioms in `../coq/foundations.txt`.

[`ORDER.txt`](ORDER.txt) lists every Coq module by dependency layer (34 layers) with its line count. Port each layer from the top of the file down, and make sure each file builds before you start the next one.

## Conventions

- Keep the Euclidean `length2`, `sqdist`, `norm2` and `range` explicit. **Do not use `‖·‖` on `ℝ × ℝ`.** In Mathlib it is the sup norm.
- `derivable_pt_lim f t d` becomes `HasDerivAt f d t`. `continuity_pt f t` becomes `ContinuousAt f t`. `ContinuousAt` from `Model.v` becomes `ContinuousAt'`, which stays componentwise.
- `0 <= t <= b` becomes `0 ≤ t ∧ t ≤ b`. Keep hypothesis shapes identical to the Coq ones so that call sites port mechanically.
- Tactics: `lra` becomes `linarith`, `nra` becomes `nlinarith` (add hints like `sq_nonneg _`), `field` becomes `field_simp` and then `ring`, and `lia` becomes `omega`.
- Use Mathlib wherever it shortens a proof, for example `exists_hasDerivAt_eq_slope` (MVT), `IsCompact.exists_isMinOn` (extreme values), ODE uniqueness, Grönwall and the inverse function theorem. Note each deviation from the Coq proof in the file header, as `Uniqueness.lean` does for `extendH`.
- `x / 0 = 0` in Lean. Check any Coq lemma that divides by a quantity that can vanish.
