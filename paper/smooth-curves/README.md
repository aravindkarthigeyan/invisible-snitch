# Exact capture on smooth planar curves

[Read the 12-page draft](curves.pdf) · [Explore the first cut](https://aravindkarthigeyan.com/invisible-snitch/viz/curves.html) · [LaTeX source](curves.tex) · [Review status](../../docs/STATUS.md)

**Research draft, December 2026.** This is an AI-assisted proposed proof. AI reviewers examined the geometry and the final sweep. Independent human verification of the draft is still pending. [Coq now verifies the theorem](../../formal/coq/Capture.v) by a modified proof. The [geometry guide](../../formal/coq/GEOMETRY.md) explains the straight turn that replaces the rotating maneuver.

## What changes when Harry knows a curve?

Instead of knowing a single distance, Harry knows a set $C$ of possible starting points. An unknown point $x$ in $C$ fixes the Snitch's start. Harry knows its speed $0<v<1$ and commits to one path in the plane at speed at most one. He may wait or change direction instantly. He gets no observations before contact.

The draft claims that for each such speed and each finite collection of pairwise disjoint smooth compact embedded arcs and simple closed curves avoiding the origin, there is a single path with

$$
\sup_{x\in C} \tau_x(H) < \infty,
$$

where $\tau_x(H)$ is the first time Harry and the Snitch coincide. Each component is $C^\infty$ with nonzero tangent, including at arc endpoints. The claim covers a nonconvex boundary and the choice between two concentric circles. A whole annulus and arbitrary rectifiable curves lie outside its scope.

The [earlier circle paper](../snitch.pdf) gives a concrete deadline of $13.1d$ when $v\le 0.0058$. This draft uses a different construction and gives no comparable numerical deadline.

## A ray that hits the boundary three times

![The same ray crosses a bent ellipse three times. After Harry catches the nearest candidate and waits, the remaining curve has two distinct limiting endpoints.](cut.png)

The example on page 12 starts with $(4\cos s,\sin s+8\cos^2 s)$ at speed $v=1/2$. Waiting at the origin would leave all three highlighted candidates on the same ray. Instead, Harry runs to the first contact and then waits for two time units. The two sides of the cut now have limiting endpoints $\sqrt{3}$ apart. The other two candidates survive.

## Machine-checked results

The [Coq development](../../formal/coq/) proves the sweep lemma on pages 9–11 by a modified transport argument. It permits a Lipschitz highest derivative in place of one more continuous derivative. At speed $V=1-1/p$, the deadline can be made as close to $p$ as desired by shrinking the permitted graph size.

[FirstCut.v](../../formal/coq/FirstCut.v) proves that the two sides of a transverse stop give distinct limiting endpoints after the wait, including the $\sqrt{3}$ gap above. [The geometry guide](../../formal/coq/GEOMETRY.md) explains how these endpoints fit into a global parametrization of the opened loop.

## Where to check the argument

| Pages | Question | Step to inspect |
| --- | --- | --- |
| 2–3 | How can a closed loop become an arc? | The two sides separate after a stop and wait. Passing an earlier crossing instead allows a smooth completion using an odd root. |
| 4–6 | How can Harry reshape the possible positions? | The three maneuvers in moving coordinates approximate the map $(x,y)\mapsto(y,-x+ky^2/4)$. Check the cancellation in equation (6). |
| 7–8 | Why is approximation enough? | Having disjoint bearing intervals and nonzero bearing derivatives survives small changes in position and tangent. The next wait uses the actual resulting graphs. |
| 9–11 | Where does **exact** capture enter? | The transport equation controls the moving graph at its diagonal. The physical clock then makes every target meet Harry in finite time. |

## Reproduce the checks

Run these commands from this directory. The PDF builds with pdfLaTeX and the included [vector figure](cut.pdf). After cloning the repository, open [the walkthrough](../../viz/curves.html) in a browser to step through the first cut.

```sh
pdflatex -interaction=nonstopmode -halt-on-error curves.tex
python check_shear.py
python -m pip install sympy numpy scipy matplotlib
python check_identities.py
python example.py
```

- [check_shear.py](check_shear.py) uses only the Python standard library. It checks eight offsets at three speeds and five scales, then repeats the calculation with a smaller step. Compare [the sample output](check_shear.txt).
- [check_identities.py](check_identities.py) checks the straight-run derivatives, the turn and selected sweep identities using SymPy.
- [example.py](example.py) regenerates both figure formats. Rerun pdfLaTeX to include a regenerated figure in the paper.

The scripts cover selected calculations. To rebuild the formal results from this directory, run the following with Coq 8.20.1 and GNU Make.

~~~sh
make -C ../../formal/coq -j4 verify
~~~

[LoopCut.v](../../formal/coq/LoopCut.v) verifies the first loop cut. [FarLanding.v](../../formal/coq/FarLanding.v) proves the entire passage from separated regular projections at sufficiently large distance to exact capture. [Surgery.v](../../formal/coq/Surgery.v) proves global smooth parametrization after a cut and decreases the number of loops by one. [Capture.v](../../formal/coq/Capture.v) proves physical reshaping and the full theorem. The proof chooses a fixed path and deadline before quantifying over the starting point. [Circle.v](../../formal/coq/Circle.v) gives explicit corollaries for one, two and finitely many concentric circles.

The [repository licenses](../../LICENSE) apply to this directory. The paper and documentation use CC BY 4.0 and the Python scripts use MIT.
