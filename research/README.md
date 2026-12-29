# Capture time for an invisible fleeing target

How long must one predetermined path take to catch every possible start on a circle? The [original project](../README.md) proves exact capture for every fixed speed below one. These notes investigate the deadline, especially as the target speed approaches one.

**Research draft for independent review.** The reports were developed with AI assistance. Here **PROVED** identifies a written proof in the notes, **QUOTED** identifies a result used from another source, and **CONDITIONAL** identifies an implication with outstanding hypotheses. **NUMERICAL** estimates, **HEURISTIC** predictions and **REFUTED** proposals appear in the chronological record. The Lean files verify selected steps. The full asymptotic bounds have not been checked end to end in a proof assistant.

## Main results in the draft

Harry starts at the center, moves at speed at most one and chooses his path before learning the starting direction. The target starts at distance $d>0$ and moves directly away at speed $0<v<1$ until first contact. Let $T(v)$ be the infimum deadline for exact capture of every direction. Write $P=1/(1-v)$.

**PROVED by analysis in the linked drafts.** The strongest high-speed estimates in this collection are

$$
\liminf_{v\uparrow 1}\frac{T(v)}{dP^2}
\ge \frac{379919}{22075}\exp\left(\frac{2\pi}{3\sqrt 3}\right)>57.66,
\qquad
\frac{T(v)}{d}\le \exp(CP).
$$

The lower estimate is asymptotic. The upper estimate holds for all speeds with an uncomputed absolute constant $C$. **Whether the deadline grows polynomially remains open.**

| Question | Result | Proof and dependencies |
|---|---|---|
| How does the lower bound grow? | The [original G2](../record/tex/sec_G.tex#L90) gives limiting lower coefficient 2. Two reversals of radial order give the estimate above. | [Round 31](31-lower.md) builds on [Round 29](29-lower.md) and [Round 27](27-lower.md) |
| Can one path meet an exponential deadline? | A prescribed maneuver followed by an exact sweep gives the upper estimate above. | [Round 26](26-upper.md) and [sweep improvements](28-upper.md) |
| Is there an explicit all-speed deadline? | With $p=\lceil P\rceil$ and $V=1-1/p$, one deadline in units of $d$ is $(V/v)3\cdot10^{21p+81}p^{2p+9}$. | [Round 2](02-upper.md) |
| What happens at half speed? | $36.66<T(1/2)/d\le140000$ | [Lower](21-lower.md) and [upper](16-upper.md) with [arithmetic certificates](certificates/) |
| What happens near zero speed? | $T(v)/d=1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$, where $G_{\rm Cat}$ is Catalan's constant. | [Lower](01b-slow.md) and [matching upper](06-upper.md) |
| Does exponential transverse stretching force exponential length? | After the first straight chase the front has length $d(4P+4\sqrt{2P}+O(\log P))$. The cost of catching that front is a separate question. | [Round 13A](13a-cancellation.md) and [exact sweeps of selected arcs](30c-parabola.md) |

## From a finite grid to the circle

Let $T_N(v)$ be the worst optimal time for at most $N$ possible directions. The path may depend on the known set. [Round 4](04-upper.md) gives $T_N(v)\le C(N)dP$, uniformly in the spacing, with unknown dependence on $N$. The [compactness argument](finite-to-circle.md) gives $T_N(v)\uparrow T(v)$ for each fixed speed. For each fixed $N$, the ratio $T_N(v)/T(v)$ tends to zero as $v\uparrow1$.

**PROVED in the [finite grid note](finite-grid.md).** Even for equally spaced directions, the optimal deadline is at least

$$
\frac{dP}{16}\min\{1+\log N,P\}.
$$

The proof orders grid points by their actual capture times and counts the gaps left when long chords are removed. This transfers the winding argument to a finite set without assuming that Harry catches the intermediate directions.

| Threshold | Definition | What is known here |
|---|---|---|
| $M(v)$ | Least $N$ with $T_N(v)\ge dP^2$ | $M(v)\to\infty$ and $M(v)\le\lceil 10^5\,64^{P-1}\rceil$ |
| $N_*(v)$ | Least $N$ with $T_N(v)\ge T(v)/2$ | $N_*(v)\ge M(v)$. Its rate of divergence is open. |

**CONDITIONAL.** An upper estimate $T_N(v)\le C dP(1+\log N)$ uniform in both parameters would give a matching order for $\log M(v)$. Controlling $C(N)$ in the [alignment argument](04b-joining.md) is a natural place to start. The two thresholds could have different orders.

## How to check the work

- [Source comparison](00-baseline.md) records the baseline commit, theorem names, scope and corrections.
- [Lean guide](lean/) gives the pinned version, build commands and the boundary between formal results and hypotheses.
- [Certificate guide](certificates/) lists all Python and Rust checks, their purposes and the required arithmetic settings.
- [Chronological index](INDEX.md) includes earlier estimates, failed approaches and supporting arguments. Tables and subjective probabilities in those reports reflect their respective rounds. Later rounds supersede earlier estimates.

The original [Coq development](../formal/coq/) is independent of this directory.
