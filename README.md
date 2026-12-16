# The Invisible Snitch

Can one path catch an invisible target that always runs directly away? Harry knows its speed and the set of possible starting points. He has to choose his entire path before he starts.

[![One path, every start. A gold path sweeps a spiral of fleeing targets. Open the interactive atlas.](docs/images/pursuit-atlas.svg)](https://aravindkarthigeyan.com/invisible-snitch/viz/atlas.html)

**[Explore the interactive atlas](https://aravindkarthigeyan.com/invisible-snitch/viz/atlas.html)** · [Go straight to exact capture](https://aravindkarthigeyan.com/invisible-snitch/viz/atlas.html#capture) · [Offline file](viz/atlas.html)

Pick a point on the spiral, switch to **Space–time** and watch its path meet the pursuer’s. The five studies use different starting sets. The spiral shows a numerical example. The two-run example has a [proved deadline of $79/31$](formal/coq/Curved.v).

| Where can the Snitch start? | What the argument gives | Read it |
|---|---|---|
| On a circle of known radius $d$ | Exact capture by $13.1d$ for $v\le 0.0058$ | [Illustrated proof](paper/readable/snitch-readable.pdf) · [Explicit bound](paper/snitch.pdf) |
| On smooth curves, including nonconvex boundaries or two concentric circles | **Exact capture for every fixed $0<v<1$**, [proved in Coq](formal/coq/Capture.v) | [12-page paper](paper/smooth-curves/curves.pdf) · [Guide and checks](paper/smooth-curves/) |

The [formal proof](formal/coq/) uses a different turn and a modified final sweep. Both written arguments await independent human review. The animation below shows the original circle strategy.

![The capture path from the proof: run through the front, touch down tangentially, walk the front all the way round](docs/images/design-T.gif)

## The original problem

Harry starts at the origin and can move at speed at most 1. The Snitch starts at a known distance $d$ from him, in a direction $\alpha$ that he does not know. At every moment the Snitch runs directly away from Harry at speed $v < 1$:

$$
S'(t) \;=\; v\,\frac{S(t)-H(t)}{|S(t)-H(t)|},\qquad S(0)=d\,(\cos\alpha,\sin\alpha),\qquad H(0)=0,\qquad |H'|\le 1 .
$$

Harry cannot see the Snitch until he is close to it, so he must **fix his whole path in advance**. He has a vision radius $\varepsilon \ge 0$:

- for $\varepsilon > 0$, he wins if, **whatever the starting direction** $\alpha$, he comes within distance $\varepsilon$ of the Snitch at some time;
- for $\varepsilon = 0$, he must land **exactly** on the Snitch.

**Question:** for which Snitch speeds $v$ can Harry guarantee a win, and how long does it take?

Because Harry's path cannot depend on $\alpha$, he is really chasing every possible Snitch at once: one for each starting direction. Together these form a curve, the **front**, that spreads outward as Harry moves. Winning means sweeping the whole front.

The problem was posed in the video [*The Invisible Golden Snitch Riddle*](https://youtu.be/0xVusHRQePQ) (channel DON'T PANIC MATH), together with the author's notes ([Drive folder](https://drive.google.com/drive/folders/1BZDTF5uLdSdwhBKyj1G7YVmpgvtjJJr8)). The author conjectures that Harry wins for every $v < 1$, even with $\varepsilon = 0$.

## Smooth curves and all speeds below one

The [new draft](paper/smooth-curves/curves.pdf) asks what happens if Harry knows a smooth curve instead of one distance. A single ray can cross a nonconvex boundary three times. Waiting at the origin keeps all three candidates on that ray.

Harry first catches the nearest candidate on the ray and waits. This opens the loop into an arc. He then uses distant maneuvers to arrange the remaining arcs on disjoint intervals of bearing. The last step uses a moving graph to sweep them exactly.

**[Step through the first cut](https://aravindkarthigeyan.com/invisible-snitch/viz/curves.html)** · [See the example and proof map](paper/smooth-curves/) · [Review the source](paper/smooth-curves/curves.tex)

The theorem covers a finite disjoint union of smooth compact embedded arcs and simple closed curves avoiding Harry's starting point. The path may depend on the curves and the known speed. The draft gives no numerical deadline.

[**The Coq proof**](formal/coq/Capture.v) gives one finite deadline and one predetermined path for all starting points. [Directions.v](formal/coq/Directions.v) states and proves the original circle result in coordinates for every positive radius and every fixed $0<v<1$. [Circle.v](formal/coq/Circle.v) covers any finite list of concentric circles. [Threshold.v](formal/coq/Threshold.v) proves that the speed threshold is sharp whenever the starting set contains a nonzero point. See the [proof guide](formal/coq/GEOMETRY.md) and [verification commands](formal/coq/#reproduce-and-inspect).

## The original circle result

> **Theorem.** If $v \le 5.8\cdot 10^{-3}$, then for every vision radius $\varepsilon \in (0, d)$ there is an explicit path, fixed in advance and of speed at most 1, along which every starting direction is seen by time $13.1\,d$.
>
> **Corollary (exact capture).** If $v \le 5.8\cdot 10^{-3}$, a single path of speed at most 1 lands exactly on the Snitch, whatever its starting direction, by time $13.1\,d$.

Neither the speed limit nor the time depends on $\varepsilon$, and that is what makes the corollary work. Paths that see everything by a fixed time, for vision radii shrinking to 0, converge to a path that catches everything exactly.

The speed limit is small because the proof is still conservative, not because the path stops working. In simulations the same path sweeps the front, in a time that does not depend on $\varepsilon$, up to about $v = 0.2$.

## How the circle path works

**[▶ Try the interactive simulation](https://aravindkarthigeyan.com/invisible-snitch/viz/)**: adjust the Snitch's speed and the vision radius, and compare with the obvious start the proof avoids.

1. **Run through.** Harry runs straight out along a line, through the front and a distance $d$ beyond it. Stopping at first contact would leave a corner in the front; running through leaves it smooth, apart from a small hole of directions he has already seen.
2. **Touch down.** He turns and runs straight at the candidate at angle $\arccos(v + 1/t_1)$, chosen so that this second run meets the front **tangentially**.
3. **Walk.** From the touch-down point he walks along the front in steps of length $\varepsilon$, always heading for the next unseen candidate.
4. **Close.** After going all the way round, he walks into the end of the front he left behind at touch-down. Because he left it tangentially, that end has not curled into a spiral, and the walk finishes.

## The circle proof in one page

The difficulty is near Harry. As he approaches a piece of the front, the Snitches there are pushed sideways, and small kinks get amplified. Any uniform bound on the front's shape blows up as $\varepsilon \to 0$. The proof instead tracks, for every pair of points on the front, the gap between the arc length and the straight-line distance. It shows this gap stays small **at every scale from $\varepsilon$ up to a fixed size**, with constants that do not depend on $\varepsilon$.

| Step | Statement | Paper |
|---|---|---|
| Touch-down data | The two straight runs have exact formulas, so the front at touch-down is known exactly. Its tilt shrinks at small scales, both ahead of Harry and at the end he leaves behind. | §6–7 |
| End theorem | Walking the front in steps of $\varepsilon$, the arc-versus-chord gap of every pair stays bounded at every scale, right up to the last end. | §3–4 |
| Departure | The end left behind at touch-down keeps its shape while Harry walks away from it, then rejoins the main argument. | §5 |
| Assembly | For every $\varepsilon$ and $v \le 5.8\cdot10^{-3}$, every direction is seen by time 13.1. | §8 |
| Exact capture | A time bound independent of $\varepsilon$ passes to the limit $\varepsilon \to 0$. | §2, Cor. 1.2 |

A longer plain-language walkthrough is in **[docs/PROOF_OVERVIEW.md](docs/PROOF_OVERVIEW.md)**.

## Two versions of the circle proof

| | [Readable version](paper/readable/snitch-readable.pdf) (42 pages) | [Explicit version](paper/snitch.pdf) (50 pages) |
|---|---|---|
| Proves | *some* speed $v_0 > 0$ works, for every $\varepsilon$ and for exact capture | $v_0 = 5.8\cdot10^{-3}$ works, with time $13.1\,d$ |
| Style | Story and pictures first: a 17-page main text with every step stated and explained, complete proofs in three appendices | Every constant tracked to a number |
| Computer checks | None; every estimate can be checked by hand | 218 numerical conditions, checked by `verify_constants.py` |

**If you want to understand why Harry wins, read the readable version.** It uses the same path and the same argument, with the constants fixed to round values and the smallness of $v$ left unquantified. That is why it can skip the numerics. It began as a user-supplied streamlined outline of the explicit paper. The outline had one false step (fixed by changing a single constant) and several steps that were only asserted. The readable version supplies all of them. It was checked by two independent AI referees and an audit of the revision.

## What's in this repository

| Path | What it is |
|---|---|
| [`paper/smooth-curves/`](paper/smooth-curves/) | Manuscript on exact capture for smooth curves, with its source, illustrated example and reproducible checks. |
| [formal/coq/](formal/coq/) | Coq proofs, [geometric results](formal/coq/GEOMETRY.md) and reproducible kernel checks. |
| [`paper/readable/snitch-readable.pdf`](paper/readable/snitch-readable.pdf) | The readable 42-page standalone proof that some $v_0 > 0$ works, with pictures and no computer step. Sources and figure scripts are in the same folder. |
| [`paper/snitch.pdf`](paper/snitch.pdf) | The explicit 50-page standalone paper proving the theorem and corollary with $v_0 = 5.8\cdot10^{-3}$. |
| [`paper/verify_constants.py`](paper/verify_constants.py) | Checks all 218 numerical conditions the proof relies on, in 50-digit arithmetic. |
| [`record/short-paper-v1.pdf`](record/short-paper-v1.pdf) | The first version of the short paper (43 pages, $v_0 = 6\cdot10^{-5}$). Version 2 sharpened three estimates (tilts, near pairs, far pairs and length) to reach $5.8\cdot10^{-3}$. |
| [`record/research-record.pdf`](record/research-record.pdf) | The full 163-page research record. It covers everything else that was found: weaker theorems for $\varepsilon>0$, lower bounds on the capture time, conditional results up to $v \approx 0.47$, refuted conjectures, and numerics. |
| [`record/reports/`](record/reports) | The research reports, referee reports and audits behind the record (the readable version's are `referee-streamlined.md`, `referee-human-*.md` and `audit-human-rev.md`). |
| [`viz/atlas.html`](viz/atlas.html) | Five interactive studies with proof links. Download this one file to run the atlas offline. |
| [`viz/index.html`](viz/index.html) | The original circle simulation. |
| [`numerics/`](numerics) | A standalone simulation of the path, the deep-scale endgame experiments, and the constant-optimisation scripts. |
| [`docs/`](docs) | The proof overview and the status of every claim. |

## Check it yourself

With Coq 8.20.1, its standard library and GNU Make installed, run the [formal proofs](formal/coq/#reproduce-and-inspect) from the repository root.

~~~sh
make -C formal/coq -j4 verify
~~~

Run `node viz/check_atlas.cjs` to check the five numerical models in the atlas. This uses only Node.js and reads the same functions that draw the diagrams.

The [smooth-curve checks](paper/smooth-curves/#reproduce-the-checks) cover the shear maneuver, algebraic identities and the three-crossing example. The commands below check the original circle paper.

```bash
pip install mpmath
python paper/verify_constants.py          # ends with: ALL 218 CONDITIONS HOLD

pip install numpy matplotlib pillow
python numerics/simulate_design_T.py --v 0.1 --eps 0.03
```

To rebuild the two circle papers, run `pdflatex snitch.tex` twice in `paper/`, or `pdflatex snitch_human.tex` twice in `paper/readable/`.

## Review status

- **Smooth curves.** [Coq proves the exact capture theorem](formal/coq/Capture.v) for the specified class at each fixed speed strictly between zero and one. The paper's rotating maneuver and transport estimates remain subject to independent review.
- **Original circle papers.** The explicit paper received two referee passes per piece and two end-to-end AI audits. The readable version received two AI referee passes and one audit. The explicit bound depends on 218 numerical conditions, several with margins below 0.1%.
- **Simulation.** The circle simulation illustrates the older strategy beyond its proven speed range. It does not implement the smooth-curve construction.

Details, including what was refuted and what was corrected along the way, are in **[docs/STATUS.md](docs/STATUS.md)**.

## How this was made

The smooth-curve draft and its walkthrough were developed with OpenAI Codex under human direction. The earlier circle papers and research record came out of a multi-agent research run with Claude (Anthropic) in Claude Code. Separate AI agents proposed proofs, ran numerical experiments, refereed each other's work independently, and audited the assembled argument. A human directed the project throughout. The research record keeps the full trail, including the mistakes that were caught.

## License

Code is under the [MIT License](LICENSE). The papers and documentation are under [CC BY 4.0](LICENSE).
