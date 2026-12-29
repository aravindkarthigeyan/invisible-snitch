# Lean 4 checks for the capture-time notes

[Snitch.lean](Snitch.lean) imports all 35 modules in [Snitch/](Snitch/). The toolchain is Lean 4.37.0 with Mathlib v4.37.0. The [manifest](lake-manifest.json) pins the dependency revisions. This project is separate from the [Coq development](../../formal/coq/).

## Build

Run from this directory with the pinned toolchain available through elan. The first command fetches the Mathlib cache.

```sh
lake exe cache get
lake build Snitch
```

For individual checks, use a module target such as `lake build Snitch.Sampling`. A full build imports substantial parts of Mathlib. On memory-constrained machines, build one target at a time with `LEAN_NUM_THREADS=2`.

## What the files prove

| Mathematical step | Lean entry points | Scope |
|---|---|---|
| Pursuit dynamics | [Pursuit](Snitch/Pursuit.lean), [Ordered](Snitch/Ordered.lean) | The Hit predicate imposes the ODE before first contact. Results include noncontraction, closing, separation and accounting. |
| Fixed deadlines | [Deadline](Snitch/Deadline.lean) | Compactness of the path family and closedness of the hit conditions are inputs. |
| [Finite grid](../finite-grid.md) | [Sampling](Snitch/Sampling.lean) | Checks scalar estimates for arc distortion, omitted gaps and the deadline. The geometric covering argument and growth estimate are supplied separately. |
| [Straight-run localization](../13a-cancellation.md) | [Straight](Snitch/Straight.lean), [Cancellation](Snitch/Cancellation.lean) | Straight-run identities and estimates for the range and angular width. |
| [Exponential upper estimate](../26-upper.md) | [Kernel](Snitch/Kernel.lean), [Pulses](Snitch/Pulses.lean), [Spiral](Snitch/Spiral.lean) | Selected algebra and analytic estimates. These do not construct the full successful path in Lean. |
| [Counting reversals](../29-lower.md) | [Split](Snitch/Split.lean), [Occupation](Snitch/Occupation.lean) | Intermediate clock, ordering and measure inequalities. |
| [Improved lower coefficient](../31-lower.md) | [Delayed](Snitch/Delayed.lean) | The graph estimates assume the price inequalities. The last theorem assumes a limiting inequality and gives the rounded constant. |
| [Moment constraints](../30a-moments.md) | [Beta](Snitch/Beta.lean), [Moments](Snitch/Moments.lean) | Integral and polynomial identities used for a partial sweep. |

The hypotheses of each declaration specify what remains to connect it to the problem. In particular the imported modules do not prove the high-speed asymptotics from first principles. The [Python and Rust certificates](../certificates/) are separate programs.
