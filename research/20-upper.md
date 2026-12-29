# Round 20 · Spiral runs reduce the logarithm to order at most P log log P

**PROVED by analysis.** For $P=1/(1-v)$, $p=\lceil P\rceil$, $V=1-1/p$ and sufficiently large $p$,
$$
 \boxed{\quad T(v)/d\le U_{20}:=\frac Vv
 \left(C\,\log p\,\log\log p\right)^p .\quad} \tag{20.1}
$$
The constant $C$ and threshold are absolute and not computed. In particular
$$
 \limsup_{v\uparrow1}\frac{\log(T(v)/d)}{P\log\log P}\le1,\qquad
 \frac{\log(T(v)/d)}{P\log P}\longrightarrow0 .
$$
This improves [round 18](18-upper.md) in the order of the upper bound on the logarithm. It leaves C1 undecided.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| All speeds | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED with QUOTED inputs in [round 7](07-lower.md) |
| $v\uparrow1$ | liminf after multiplication by $(1-v)^2$ strictly above 15.71 | $U_{20}$ | PROVED in [round 19](19-lower.md) and here |
| $0<v\le1/2$ | first row, at $1/2$ about $33.1958$ | also $140000/(2v)$ and slow-speed estimates in [the baseline](00-baseline.md) | PROVED, lower decimal NUMERICAL, slow estimates QUOTED |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED in [round 6](06-upper.md) |
| Fixed $N$ | $P$, also the spacing result in [round 13](13-lower.md) | $C(N)P$ | PROVED |

## HEURISTIC selection and tests

1. A constant logarithmic spiral has a saddle and a sink with the slow attraction rate **greater** than the escape rate, 65%. The nonrotating model has the reverse inequality. A comparison valid at all angular speeds would refute it. If true this could multiply the angular distortion of round 18.
2. The saddle's positive unstable branch actually reaches the sink with nonzero coefficient in the slow direction, 65%. A surrounding cycle or a special orbit joining along the strong stable curve could defeat the proposed rate. This gives a real passage.
3. The power produced in such a passage is controlled over a fixed sector of complex logarithms, 65%. A nonremovable periodic term in the complex log variable would obstruct the required derivative estimates. The exact autonomous equation suggests one can use complex time to pass the saddle.
4. Repeating these passages alone gives C1 using the prefix of round 12, 25%. The remaining loss of analytic width in the very first input coordinate could survive every repetition. This was the main obstruction after testing.

All choices use positive ranges. The spiral is valid even if the speed bound is decreased to the target speed during these runs. A fixed list of two or three directions would not test the uniform analytic widths. A single circular motion has no increasing scale in these coordinates. A straight run is the zero-rotation limit and fails to give the desired rate ratio. The small-speed estimates are unaffected.

## PROVED · Construction and proof

* [Part A](20a-spiral.md) supplies explicit parameters near the merging of two planar equilibria. The proof uses a trapping wedge and estimates the nonlinear orbits at both ends in complex time. A passage reverses the order of the logarithms and expands their differences by a factor $\gamma>1.4$ up to a uniform small error.
* [Part B](20b-iteration.md) gives the whole path. Prepare the arc using the three polynomial-scale operations of [round 12](12b-scales.md). Use $O(\log p)$ spiral runs with intervening waits. The sum of their logarithmic scale costs is $O(p)$ and the cumulative expansion is comparable to $p$. This cancels the analytic width loss of the final $p$th root. The remaining width comes from the preliminary arc. A retreat, an approach toward an unoccupied virtual direction and the [real sweep](18a-real.md) now give (20.1). There is no averaging error in this construction.

The path is fixed in advance. The sector estimates prove properties of the real analytic continuation and do not prescribe nonreal controls. All real trajectories follow the original law until exact first contact. The time bound concerns the entire circle, including labels arbitrarily close to the first one.

**PROVED conditional reduction.** If the starting arc of part B can be prepared, at cost $\exp(O(p))$ and with range bound $\exp(O(p))$, with the same normalized angular interval but a fixed positive lower bound on its tube width, then C1 follows. In part B replace $\Delta$ by a small fixed constant, take $B_0$ equal to the new range bound, and take $F=C_*^p$. All inequalities remain valid, after shrinking the initial complex tube so that the logarithm and derivative estimates hold. In particular the variation of the incoming radius need not be small in absolute units. The first wait in the repeated runs normalizes it.

## Checks and failures

* **REFUTED**, the conjecture that the escape eigenvalue must dominate the slower sink rate in every such spiral. The rescaled eigenvalues tend to $\sqrt{7/4}-1$ and $-1/2$. At zero angular speed, in contrast, the respective rates are $U/(1-U)$ and $U/(1+U)$.
* **Abandoned** as a proof of C1, increasing the number of repetitions while keeping the same input estimates. Each passage expands both the useful log variations and their total span. Expanding by a further unbounded factor would raise the physical logarithmic cost beyond $O(p)$ under the present time choices.
* A fixed angular interval in the complex plane cannot directly accommodate the complex orbits during the transition. It is important that the entrance and exit estimates use complex-time segments with real parts increasing, and that the passage is autonomous. There is no implied statement of boundedness along all real-time complexified orbits.

## HEURISTIC ranking after proof

1. $T/(dP^2)\to\infty$, 70%. The two macroscopic arms should require separation with different radial rates. A quadratic construction would refute this.
2. C1, $\log(T/d)\le CP$, 65%. A fixed-width incoming arc would now suffice. A necessary diverging factor would disprove it.
3. A coefficient strictly above 16 in the quadratic lower bound, 65%. The actual range of the first target constrains the reversal control. An example below that coefficient would refute it.
4. C3, $T/d\ge cP^3$, 40%. Current reversal estimates are still bounded per pair in the high-speed limit. A subcubic upper bound refutes it.
5. C2, $\log(T/d)=\Theta(P)$, 30%. Polynomial growth or growth above every fixed exponential would refute it.

**Most important missing lemma.** Produce one interval of uniformly analytic normalized bearing data at cost $\exp(O(p))$, or avoid its necessity by a different treatment of the two transitions in the initial arc. For the next lower round, test whether a bound on a center of several targets improves the perimeter inequality or reversal cost.
