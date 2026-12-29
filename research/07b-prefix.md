# Round 7 · An arbitrary opening followed by a long constant-velocity leg

**PROVED.** There is an absolute $P_0$ (not computed) with the following property. Write $P=1/(1-v)$. If $P\ge P_0$ and a successful path has **constant vector velocity** for duration $dD$, starting at time $d s$ with
$$
 0\le s\le 10^{-3}\log\log P,\qquad P/\log P\le D\le P/8 ,
$$
then
$$
 T_{\rm path}/d\ge10^{-5}DP\log P . \tag{7.3}
$$
No straightness or speed condition beyond the ordinary speed limit is imposed before or after this leg. The leg itself can have any constant velocity, including zero. This also applies to any qualifying subinterval of a longer leg. Thus a bounded arbitrary preparation followed by a constant-velocity leg lasting a fixed positive multiple of $dP$ cannot achieve quadratic order. This is a lower bound on that class of paths. The upper construction [in round 2](02-upper.md) belongs to that class with $s=0$, constant velocity of magnitude $v/V$, and $D=P/8$ for large $P$.

### Analytic size of the incoming arc

Normalize $d=1$ until stated otherwise. Use $X(\theta)$ for the relative position at the start of the leg. All labels are still alive. Throughout the opening the ranges are at least $1-s/P\ge.9$ and at most $1+2s=:B_0$. As functions of the initial angle, the two Cartesian components of $X$ are holomorphic on the tube of width
$$
 h=10^{-3}e^{-10s}
$$
about the real axis, bounded by $B_0+1$. To verify this, start the solution with a complex angular displacement $|z|<h$. The initial Hermitian displacement is at most $3|z|$ by sine and cosine. In the $1/10$-neighborhood of each real position of norm $r\ge.9$, complex normalization $Z/\sqrt{Z\cdot Z}$ has derivative of norm at most 10. Indeed $|Z\cdot Z|\ge r^2-.2r-.01\ge .75r^2$ and $|Z|\le r+.1$. Use the derivative $I/\sqrt{Z\cdot Z}-ZZ^\top/(Z\cdot Z)^{3/2}$. Grönwall thus keeps the displacement below $.003$ through the opening. Local holomorphic dependence and continuation are justified as in [round 5](05-lower.md), and periodicity extends to the tube.

In coordinates with the first axis along the leg, write $X=(x,y)$. Each parameter interval on which $|y|\le e^{-P^{3/4}}$ has length less than $e^{-P^{1/3}}$. Indeed suppose otherwise. Apply the small-diameter disc estimate of [round 5](05a-straight.md) to $y/(B_0+1)$ about the interval midpoint, on radius $r_0=e^{-P^{1/3}}/2$ (take a subinterval of the stated length). On radius $r_0/8$ the bound is $e^{-P^{3/4}/2}$. Interpolate to radius $h/8$ using outer radius $h/2$ by the same log-radius maximum principle. The negative log bound at $h/8$ is at least
$$
 \tfrac12 P^{3/4}\,\log(4)/\log(4h/r_0)\ \ge P^{3/8}
$$
for all sufficiently large $P$. Propagate by steps $h/8$ along the real axis for at most one period, losing at most a factor two in the negative log per step. There are at most $60/h=O((\log P)^{.01})=o(\log P)$ steps. This would force $|y|=o(1)$ everywhere, impossible since the front winds once around the origin while staying outside radius $.9$. All estimates here are uniform in the opening. In particular, by Cauchy's derivative estimate, on any such small-value interval $x$ and $y$ vary by at most
$$
 2(B_0+1)h^{-1}e^{-P^{1/3}}\le e^{-P^{1/4}}. \tag{7.4}
$$

### Two levels and the axial invariant

Suppose to the contrary $T_{\rm path}<10^{-5}DP\log P$. Write $w$ for the constant speed on the leg. The first-hit time $t_*$ satisfies $2v t_*\le(1-v)T_{\rm path}$ by G1 and first-contact length accounting, so its label stays at range at most $t_*/P=O(\log P)$ through the leg by closing. All times of this leg precede $P$. Because $\rho'\ge v-w$ there, $(v-w)D\le O(\log P)$. Also $w\le1$, hence $|v-w|D=O(\log P)$ and $w\ge.9$ for large $P$. This already treats the zero-speed case by contradiction.

Let $b=x+(v/w)\rho$ along the leg, using the moving relative coordinates. Direct differentiation gives
$$
 b'=(v^2-w^2)/w,\qquad
 \rho'=2v-w b/\rho .
$$
Thus $|b|=O(\log P)$ uniformly throughout, and there is an absolute $C$ so that for $\rho\ge C\log P$ we have $\rho'\ge1.8$. A label ending the leg with $\rho_f\le D$ must stay below this threshold through at least the first third of the leg. Otherwise it would increase on the rest at rate at least $1.8$ and exceed $D$. Since $y'=vy/\rho$, its incoming transverse coordinate satisfies
$$
 |y|\le C\log P\,\exp(-vD/(3C\log P))\le e^{-P^{3/4}}.
$$
Such a label must start with $x>0$, because if $x\le0$ it stays nonpositive, with $\rho'\ge v$, and reaches the threshold before $D/3$.

By winding there are incoming labels on both positive and negative axes. The former ends with $\rho_f=\rho+(v-w)D=O(\log P)<D/2$, the latter with $\rho_f=\rho+(v+w)D>D$. Along an oriented label arc joining these, take the **last** point $A$ of final radius $D/2$, then the first point $B$ of final radius $D$ after it. The whole interval from $A$ to the negative-axis label $N$ has final radius at least $D/2$; the subinterval from $A$ to $B$ has final radius at most $D$. On that subinterval the incoming $b$ varies by at most $10e^{-P^{1/4}}$ by (7.4), so its final value does too. At $A$, incoming $b\ge .8$ for large $P$. At $N$ it is $(v/w-1)\rho=o(1)$, uniformly since $B_0=O(1+\log\log P)$. Final $b$ values at $A,N$ therefore differ by at least $.7$, because their increments are identical.

### Analytic approximation after the leg

Use units of $D$ for lengths and times and $K=T_{\rm path}/(DP)$, so $1\le K<10^{-5}\log P$ by closing at $N$. The [round 5 analytic approximation](05-lower.md) applies from the end of the leg to the arc from $A$ to $N$. Its proof uses only a range floor of $1/2$ in the chosen units, a deadline at most $KP$ and $K\ge1$. Write $B_*(q)$ for its map. The function
$$
 f(q)=B_{*,x}(q)+(v/w)\sqrt{B_*(q)\cdot B_*(q)}-b_f(A)/D
$$
is holomorphic on the $1/100$ tube with bound $10(K+2)$. Indeed the proof gives complex increments at most $1/100$ from real vectors of norm at least $1/4$, keeping the square-root argument in the right half-plane. The endpoint in (5.3) is being compared at the time of the leg's end. On the $q$ image of $[A,B]$ the analytic estimates and the invariant give $|f|\le e^{-P^{1/7}}$ for large $P$, since $P^{1/6}/(4K)\gg P^{1/7}$. This image contains a real interval of length $.4$ because the two endpoint ranges differ by $1/2$ in these units and $B_*$ is 1-Lipschitz. At $q(N)$ instead $|f|\ge .6/D$. Apply round 5 propagation with the same radii and at most $3201K$ steps. This implies
$$
 P^{1/7}2^{-1-3201K}\le\log(10(K+2) D/.6),
$$
impossible for large $P$ since $1/7-3201\cdot10^{-5}\log 2>0$. This proves (7.3). All small-value intervals used for analytic continuation are images of actual connected label arcs. Only the auxiliary comparison trajectories used to define $B_*$ are artificial.

## Checks and new conjectures

**Abandoned.** A real-analytic parametrization of a limiting high arc could retrace a segment through a fold. Uniform boundedness of its holomorphic extension alone does not preclude this. For example $q\mapsto(1-q^2,\epsilon q)$ on $[-1,1]$ does exactly that in the limit. No conclusion about the attainability of this example by pursuit is intended. The argument above uses quantitative flatness of a scalar invariant before taking a limit. A merely small change in Harry's velocity need not give errors small enough for this proof.

**HEURISTIC ranking.**

1. C1 by a new landing mechanism, 50%. A controlled approach with different angular scaling may handle the noncircular residual. A superexponential lower bound would refute it.
2. $T/(dP^2)\to\infty$ for all paths, 60%. The analytic condition now excludes a large class of natural starts. A quadratic construction using persistent turning refutes it.
3. C3, $T/d\ge cP^3$, 40%. One would need quantitative continuation over a much larger relative scale, or different lower-bound information. A subcubic construction refutes it.
4. A useful explicit bound at $v=1/2$ via a special sweep equation of order two, 80%. A curvature explosion under the real-variable evolution would defeat this proof. This could save many orders of magnitude at moderate speed.
5. C2, $\log(T/d)=\Theta(P)$, 25%. A polynomial strategy or a larger required logarithmic growth rate would kill it.

**Most important missing lemma.** For arbitrary turning on every long interval, find a scalar observable with analytic continuation and a variation estimate analogous to the axial invariant. The next upper-bound round investigates the low-order sweep and a possible high-speed extension.
