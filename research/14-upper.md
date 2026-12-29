# Round 14 · Removing both additional logarithmic factors

**PROVED.** Let $P=1/(1-v)$, $p=\lceil P\rceil$, $V=1-1/p$. For all sufficiently large $p$ there is a single predetermined strategy with
$$
 \boxed{\quad T/d\le U_{14}=\frac Vv(Cp)^p,\qquad
 \log(T/d)\le p\log p+O(p).\quad} \tag{14.1}
$$
Here and throughout this round absolute constants in asymptotic inequalities, including $C$ and the threshold on $p$, are **not computed**. This removes $(\log p\,\log\log p)^p$ from [round 12](12-upper.md) up to a constant to the power $p$. It does **not** prove C1. We use a slow exit from a quadratic fixed point of a bearing map, followed by contraction at another fixed point. Both come from real straight runs at speed $V$. The estimates below explain how to realize this map with actual ranges.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| All speeds | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED with QUOTED inputs [round 7](07-lower.md) |
| $v\uparrow1$ | $(C_{11}-o(1))P^2$ | $U_{14}$ | PROVED [round 11](11-lower.md) and here |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |
| $0<v\le1/2$ | first row | also $U_8$ and the quoted slower-speed bounds in [baseline](00-baseline.md) | PROVED and QUOTED |
| Equally spaced $N$ | lower bounds in [round 13](13-lower.md) | $C(N)P$ | PROVED for finite lists |

## HEURISTIC selection and tests

1. Use disc radii proportional to angular distance from the final endpoint (95%). Near that endpoint $z^p$ is changing slowly in absolute terms. A singularity closer than its distance to the endpoint divided by a large factor would defeat this. It could remove one logarithm even with the old path.
2. Two short runs with a radial reset and a rotation of coordinates realize a map with a quadratic fixed point and a distinct attracting fixed point (85%). The first-order effects cancel, leaving a second harmonic. If the two relevant extrema have the same height this can fail. This would produce strongly nonuniform angle compression.
3. An iteration of this map can yield relative analytic radii bounded below by a constant on the full interval (75%). Parabolic distortion and the accumulation of range errors in the actual path are the main tests. This would give (14.1).
4. The same proof works for C1 on increasing the number of iterates to order $p$ (15%). The analytic tolerance in the final power coordinate then has to be much larger. An oscillation in the logarithm of the angular coordinate, even a very small one, is a possible obstruction.

All motions through these angular preparations are at speeds 0 and $V$, so the range of a nonzero label never reaches zero there. A fixed finite list would not test the uniform disc estimates. Constant steering without changing the reference axis leaves antipodal equilibria with a different fixed-point structure. The proof is asymptotic at high speed only. Waiting to reset the range is too expensive to use this as a small-speed estimate.

## PROVED · The ideal map

Follow the positive horizontal axis at speed $V$ for time $s/V$ from a front of radius 1. Write $A_s^+$ for the induced lift of the bearing angle, using a continuous real angle. Write $A_s^-$ for the opposite run, **also** starting at radius 1. In clock $s$ the equations are
$$
 r'=1\mp\cos\theta,\qquad \theta'=\pm\sin\theta/r .
$$
Take $\gamma=1/4$, and for fixed small positive $\epsilon$ set
$$
 G=A^-_{\epsilon+\gamma\epsilon^2}\circ A^+_\epsilon,\qquad
 G(\theta)-\theta=\epsilon^2\sin\theta(\cos\theta-\gamma)+O(\epsilon^3). \tag{14.2}
$$
This expansion is uniform with two derivatives on the circle by analytic dependence on a fixed complex neighborhood of the real initial angles, since for small times the radii stay away from zero. Directly, the initial second angular derivatives in the two runs are $\sin\theta(2\cos\theta-1)$ and $\sin\theta(2\cos\theta+1)$. The first-order cross term is $-\sin\theta\cos\theta$.

The function $\sin\theta(\cos\theta-\gamma)$ has two strict nondegenerate local minima of different heights. Its derivative is $2\cos^2\theta-1-\gamma\cos\theta$, with roots of opposite sign strictly inside $(-1,1)$ in the cosine coordinate. On the upper half the minimum is below $-1/2$ by evaluation at $3\pi/4$. On the lower half it is strictly above $-1/2$ since the added term $-\gamma\sin\theta$ is positive there. The maxima are positive. These properties persist for $(G-\mathrm{id})/\epsilon^2$ by (14.2). Fix any sufficiently small such $\epsilon$ for which $G'>0$ everywhere. If a selection rule is desired use the first $2^{-k}$, $k=4,5,\ldots$, with positive derivative and with this pattern of exactly two nondegenerate minima and two nondegenerate maxima of the displacement, the two minima negative with distinct heights, the maxima positive.

Let $A$ be the higher local minimum's argument and $\sigma=G(A)-A$. Use $F=G-\sigma$. This means that after each pair of runs the reference heading for the next pair is rotated by $\sigma$. There is no rotation of a physical relative position by decree. At $A$ and the next fixed point $B>A$ of this lift,
$$
 F(A+x)=A+x+\alpha x^2+O(x^3),\quad\alpha>0,\qquad
 F'(B)=\kappa\in(0,1).
$$
Indeed the next crossing of the height $\sigma$ occurs on a strictly decreasing portion of $G-\mathrm{id}$ before the lower minimum. The map $F$ is strictly increasing and $F(x)>x$ on $(A,B)$. It extends holomorphically to a neighborhood of $[A,B]$.

## PROVED · Distortion for the ideal iterations

In this paragraph $n_0$ is an integer tending to infinity, independent of the $n=2p-1$ used in the straight-run chart. Put
$$
 M_0=\lceil(4+4/\alpha)n_0\rceil,\qquad
 A+1/n_0\le x\le A+12/n_0,\qquad s_x=B-F^{M_0}(x).
$$
There are fixed positive constants $c,C$ such that, for large $n_0$,
$$
 e^{-C n_0}\le s_x\le e^{-c n_0},\qquad
 c n_0^2 s_x\le (F^{M_0})'(x)\le C n_0^2 s_x. \tag{14.3}
$$
All iterates are holomorphic for $|z-x|<c/n_0^2$, stay in a fixed compact neighborhood of the real orbit there, and $|B-F^{M_0}(z)|\le C s_x$. The neighborhood for the intermediate angles can be required arbitrarily small by shrinking $c$.

Here is a proof, including the dependence on the exit time. While near $A$ write $w=1/(x-A)$. The iteration is then
$$
 w\longmapsto w-\alpha+O(1/w),\qquad
 \frac{d w_{\rm new}}{d w}=1+O(1/w^2)
$$
on a complex neighborhood of the large positive axis, by the Taylor series at $A$. Choose a fixed large $W_0$ so that while real $w\ge W_0$ the decrement lies in $[\alpha/2,2\alpha]$, and so that the derivative estimate has error at most $1/2$ even within distance 1. Stop this part when $w<W_0$ for the first time. This uses at most $2n_0/\alpha+1$ iterations. The sum of $w^{-2}$ over these steps is bounded independently of $n_0$ by comparison with a series of inverse squares on a grid of spacing $\alpha/2$. Thus the positive real derivative product in $w$ is bounded above and below by positive constants. A sufficiently small fixed complex displacement in $w$ stays small up to the same step because the product of $1+C/w^2$ is bounded, integrating derivatives along segments. This applies to the stated $c/n_0^2$ neighborhood in the original variable. Conversion back at the exit time multiplies the derivative in the original variable by a factor comparable to $n_0^2$ in total, since the final $w$ is in $[W_0-2\alpha,W_0]$ and its initial value is comparable to $n_0$.

The possible exit angles occupy a compact subset of $(A,B)$. A fixed finite number of further iterations sends every such real angle into any chosen small attracting neighborhood of $B$, with remaining distance from $B$ bounded below by a positive constant for that fixed finite number. This follows by monotonicity and convergence to $B$, and strict increase keeps all finite images below $B$. These finitely many derivatives are bounded away from zero. The same complex-neighborhood control follows by continuity. Finally use the coordinate $s=B-x$. On a sufficiently small fixed disk the map has the form $\kappa s(1+O(s))$, is contracting in modulus by at least a fixed factor less than 1, and has derivative $\kappa(1+O(s))$. The products of the correction factors over any number of steps have moduli bounded above and below since the sum of the moduli of the iterates is bounded and the errors can be made smaller than $1/2$. There remain between $n_0$ and $M_0$ steps for all sufficiently large $n_0$. This proves (14.3) and the complex estimates. The exit time used in this argument is that of the real center alone, with the same number of steps used throughout its complex neighborhood.

Continue to [the physical path and the exact landing](14b-physical.md).
