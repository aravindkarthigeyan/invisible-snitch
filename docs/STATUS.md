# Status of the results

## Smooth curves · research draft

[Exact capture on smooth planar curves](../paper/smooth-curves/curves.pdf) proposes that for every fixed $0<v<1$, one predetermined path catches every target starting on a known finite union of pairwise disjoint smooth compact embedded arcs and simple closed curves. The set must avoid Harry's starting point. The draft assumes regular $C^\infty$ parametrizations and permits waits.

This would include the original circle conjecture and uncertainty between two concentric circles. The draft gives no explicit time bound. The $13.1d$ estimate below belongs to the earlier circle construction.

AI reviewers examined the geometric reduction and the smooth sweep. The [reading guide and checks](../paper/smooth-curves/) identify the approximation and exact-contact steps. The scripts test selected identities and sample a maneuver. The draft awaits independent human review.

### What Coq verifies

The [formal development](../formal/coq/) proves exact capture at every $0<v<1$ for sufficiently small graphs through the origin. It uses a modified analytic argument. At $V=1-1/p$, any prescribed relative time margin $\delta>0$ is possible for sufficiently small graphs, with deadline at most $p(1+\delta)$ and necessary time at least $p$.

The [geometric proofs](../formal/coq/GEOMETRY.md) verify the choice of a transverse ray and the first physical cut when a loop is present. They also prove exact capture for finite sets, sufficiently narrow radial graphs and sufficiently distant arcs with separated regular projections. [FarLanding.v](../formal/coq/FarLanding.v) gives the precise hypotheses. [Surgery.v](../formal/coq/Surgery.v) proves the completed front has exactly one fewer loop. Iterating gives a reduction to physical reshaping of arcs. [SurgeryArc.v](../formal/coq/SurgeryArc.v) constructs the reference arcs from the long-run data. What remains is to move every label close to its prescribed shortened position with control of the first derivative, at sufficiently large relative distance. **Existence of the required preparation for arbitrary smooth curves is unproved here.** In particular, this work does not establish the all-speeds circle conjecture.

## Original circle results checked by AI referees and audits

These results also await human review.

| Result | Where | Checked by |
|---|---|---|
| **Main theorem**: for $v \le 5.8\cdot10^{-3}$ and every $\varepsilon$, every direction is seen by time $13.1\,d$ | `paper/snitch.pdf` (version 2) Thm 1.1 | version 1 refereed twice as a standalone paper; each version-2 refinement refereed twice; two audits of version 2 |
| **Exact capture** at $\varepsilon = 0$ for $v \le 5.8\cdot10^{-3}$ | `paper/snitch.pdf` Cor 1.2 | as above |
| **Main theorem, readable form**: *some* $v_0 > 0$ works for every $\varepsilon$, with exact capture; no computer step | `paper/readable/snitch-readable.pdf` Thm 1.1, Cor 1.2 | built from a user-supplied streamlined outline (one false step found and fixed); refereed twice as a standalone paper; revision audited |
| Earlier versions: $v \le 6\cdot10^{-5}$ (time $10.13\,d$, `record/short-paper-v1.pdf`) and $v \le 4\cdot10^{-51}$ (time $19.69\,d$) | record, Thm "Main" | two referees per piece and two audits |
| $\varepsilon > 0$: every direction seen by $14.07\,d$ when $v \le 1/(22\log(d/\varepsilon)+28)$ | record, Thm D2 | two referees |
| $\varepsilon > 0$: an independent construction, $v \le 0.115/(\log(d/\varepsilon)+7.5)$, time $22.8\,d$ | record, Thm D3.1 | two referees |
| $\varepsilon > 0$: explicit path seeing every direction by $8d$ when $v \lesssim \sqrt{\varepsilon/\log(1/\varepsilon)}$ | record, Thm D1 | two referees |
| Lower bounds: any capture needs time at least $\max\{d/(1-v)+2\pi d/(1-v)^{3/2},\ (1+2\pi)d/(1-v)+2vd/(1-v)^2\}$ | record, §"constraints" | two referees |

## Conditional results from the research record

- Exact capture for every $v < 0.4748$, assuming one hypothesis about the end phase of a dyadic discrete chase. It is supported numerically but unproved. (record, Thms B2, A2.3, A3.5)

## Questions under review or still open

- Do the new geometric construction and final transport argument establish the all-speeds claim? The [draft](../paper/smooth-curves/curves.pdf) offers a proposed solution.
- How fast can the optimal guaranteed capture time grow as $v$ approaches one? The new construction does not quantify it.
- How far does the older circle strategy work? Its explicit estimates reach $0.0058$. Simulations suggest success up to about $0.2$.
- Can an immediate greedy walk finish the search after a head-on start? The new draft also stops at first contact, but then waits and reshapes the front.

## Refuted or corrected along the way

- **"The bearing angle never exceeds π" (hypothesis H):** false for some finite sets of directions. This is a computer-assisted counterexample with interval arithmetic.
- **A capture condition of the form $|\partial_\alpha S| \le C(1+t)$:** false for every $v$, since the stretch is infinite at first contact.
- **Breakdowns seen in early simulations at $v = 1/2$ and $v = 0.8$:** these were properties of the discretisation or rounding error, not of the problem.
- **A gap in a refereed proof.** One step of the round-6 touch-down proof used a reversed inequality. It mattered only for $\varepsilon$ below about $10^{-6000}$; the statement was true, and the proof was repaired and re-refereed.

## How the original circle proofs were checked

Each new proof was written by one AI agent and sent to two others. Those referees worked independently: one checked line by line, the other rebuilt the argument and tried to break it, usually with high-precision numerical tests. Fixes were applied and recorded. Then two audits read the assembled argument end to end. One checked every interface between sections and recomputed every constant; the other refereed every change made while typesetting. The reports are in [`record/reports/`](../record/reports).

None of this replaces a human referee. The argument is long, the constants are tight, and the checkers were all AI models.
