# Round 30 · Sweeping a parabolic arm and the cost of an empty interval

**PROVED.** Matching the incoming graph over an empty initial interval reduces to matching $p$ moments. The least transformed norm is characterized up to polynomial factors in the order and the inverse size of the gap. This gives an exact sweep criterion requiring bounds only over a bounded part of the right half-plane, and polynomial-time sweeps of portions of the original circle. **The full-circle deadline remains unchanged.**

| Range or family | Lower for time divided by $d$ | Upper for time divided by $d$ | Status |
|---|---|---|---|
| Full circle, $0<v<1$ | $\max(W,D_3,D_R,D_{21},D_7)$ | $U_2$, also $\exp(CP)$ | PROVED with QUOTED input G1 in [round 21](21-lower.md), $C$ uncomputed |
| Full circle, $v\uparrow1$ | $(C_{29}-o(1))P^2$, $C_{29}>52.69$ | $\exp(CP)$ | PROVED [round 29](29-lower.md) and [round 26](26-upper.md) |
| Full circle, $v=1/2$ | $>36.66$ | $140000$ | PROVED [round 21](21-lower.md) and [round 16](16-upper.md) |
| Full circle, $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |
| Parabolic portion (30.7), $v\uparrow1$ | at least $P$ | $(V/v)(1/V+4p)p^{60}$ | PROVED here |
| Forward label and $0<z\le c<2/\sqrt{27}$ on a first-stop arm with $r=p$ | at least $P$ | $(V/v)(p+(2c+o(1))p^2)$ | PROVED here |
| Forward label and $0<z\le1-4\log p/p$ on a first-stop arm with $r=p^2$ | at least $P$ | $(V/v)((1-1/p^2)p^2/V+4p^3)$ | PROVED here |

Here $P=1/(1-v)$, $p=\lceil P\rceil$, $V=1-1/p$. The last three rows are **different selections**, each with its own path, for sufficiently large $p$ with uncomputed thresholds. In each case the one-label lower bound follows by closing.

## HEURISTIC proposals and tests

1. Matching the first $p$ moments on an unoccupied range interval gives an extension with only a polynomial loss relative to a necessary boundary norm, 85%. The moment matrix in monomials is poorly conditioned. A weight enforcing endpoint derivatives could also have caused an exponential loss. This would replace an expensive cutoff under an intrinsic smallness hypothesis.
2. The boundary norm is small enough for subexponential input loss on a sector of angle tending to $\pi$ and finite radial extent, 65%. A nearby singularity to the left of the interval is the critical test. A simple derivative bound at the left edge appears exponential. Success would allow a weaker analytic target for the preparation of round 26.
3. A long equal-speed straight motion makes the true upper arm on an interior range interval close enough to a parabola for polynomial-time capture of that whole portion, 75%. The distinguished square root has a singularity on the negative real axis. The true residual can have less analytic continuation. This is an exact test on actual data.
4. The opening straight run and a single immediate sweep suffice to remove virtually all of one arm in length, 65%. The high power on that arm is favorable locally but its transformed cost grows exponentially near the bend. Slowing the first leg while retaining a fast sweep changes the ratio of powers.
5. The same conclusions suffice for a polynomial bound on the full circle, 10%. The other arm has different transverse sign, and the uncovered bend contains many original labels. Its geometrical length before this sweep is a poor estimate of the cost afterwards.

The new criteria are uniform in integer order and agree with finite polynomial reconstruction at $p=2$. A finite list supplies no transform constraint between nodes. The last three bounds use time dilation only from a specified auxiliary speed and are unaffected by similarity. The slow-speed limit has its own proof. The high-speed proofs produce actual path segments, independent of the hidden starting point.

## PROVED · Complete arguments

* [Part A](30a-moments.md) proves the boundary characterization (30.1). Integrating the graph transform against every polynomial of degree below $p$ gives the required moments. A finite system with the weight $(1-t)^4$ enforces them with a smooth join and a polynomial cost. Its norm estimate uses a direct complex-polynomial argument.
* [Part B](30b-domain.md) proves (30.4). Test the moments at $x_0=a\delta^3/32$, then integrate the transform to the first required range $a$. The fractional linear coefficient substitution of round 28 controls this with loss at most $C p^{19}a^{-7}\delta^{-1}\exp(3p\delta)$. Only a bounded sector is needed. The argument prices a smaller, less regular correction separately.
* [Part C](30c-parabola.md) gives the actual trajectories, terminal graph domains, estimates, reconstruction and deadlines. It also proves that $2/\sqrt{27}$ is the sharp exponential threshold for the unchanged initial transform on the first-stop arm at order $p$.

**Lean checked subset.** [Moments.lean](lean/Snitch/Moments.lean) proves the boundary differentiation, interval transfer, necessity of the prescribed moments and existence for every list of monomial moments of a polynomial correction with the fourth-order weight. The complex norm estimates and exact motion are paper proofs.

## Hostile checks and failures

* **REFUTED as an inference.** A fraction tending to one of the length of one arm can correspond to a vanishing fraction of the initial angular measure. The scalings of [round 13A](13a-cancellation.md) and the explicit estimate after (30.7) illustrate the distinction. No argument counts the two selected sweeps as a cover of the circle.
* **Abandoned.** Estimating the required moments separately in the monomial basis and bounding the inverse Gram matrix entry by entry. The relevant bound is the norm on polynomials of unit sup norm. An ill-conditioned choice of coordinates does not directly determine this norm.
* **Abandoned.** A direct replacement of the pulse count $Jp$ by $o(p)$ in round 26. That argument supplies a small fixed sector, and (30.4) needs an angle tending to $\pi$ to control the loss by $\exp(o(p))$. No claim is made that the latter condition is necessary.
* **PROVED for the construction.** No continuation through a physical zero is used for a target. Each piece of the artificial initial graph is used only in computing the prescribed control. The graph is exact everywhere it is occupied by a selected label.

## Ranked HEURISTIC outlook

1. $T/(dP^2)\to\infty$, 80%. Bounded budgets now face a common reciprocal-clock identity. A uniformly quadratic construction refutes this.
2. $\log(T/d)=o(P)$, 50%. The new extension lemma would allow this if the analytic coverage were enlarged in angle. A lower bound exponential in $P$ refutes it.
3. C3, $T/d\ge cP^3$, 45%. This needs quantitative lower estimates beyond compactness. A subcubic upper refutes it.
4. A polynomial full-circle strategy, 30%. The empty-interval calculation corrects one source of exponential loss. The unresolved part is simultaneous handling of both signs and the bend. A superpolynomial lower refutes it.
5. C2, $\log(T/d)=\Theta(P)$, 30%. The upper half is proved. A subexponential construction refutes this.

**Most important missing lemma.** Find a way to prepare the entire surviving arc on a sector reaching angles $\pm(\pi/2-o(1))$, with a small analytic height and only subexponential preparation time. Next return to the lower bound and test the analytic equality of reciprocal clocks.
