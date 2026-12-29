# Round 5 · Analytic continuation gives a logarithmic penalty for straight starts

In this round $P=1/(1-v)$ is real, without rounding. All logs are natural.

**PROVED.** If a successful path begins with a straight unit-speed run until the first hit, then
$$
 \boxed{\quad T_{\rm path}/d\ \ge\ 10^{-5}P^2\log P .\quad} \tag{5.1}
$$
The restriction is on the initial leg only. All later motions may be arbitrary. This refutes C5 for paths with that prefix, even if the straightening is allowed additional time of order $dP^2$. It does not refute C5 with a different prefix. A key intermediate conclusion, the analytic approximation below, holds for **all** paths.

| Range | Lower | Upper | Status |
|---|---|---|---|
| All paths, $0<v<1$ | $\max(W,D_3,D_R)$ | $U_2$ | PROVED, quoted inputs in [round 3](03-lower.md) |
| All paths, $0<v\le0.0058$ | same | $U_s$, also $10.13$ if $v\le0.00006$ | QUOTED upper inputs |
| All paths, $v\uparrow1$ | $\liminf T/(dP^2)\ge 2b(1)/(1+\log(b(1)/c(1)))$ | $\log(T/d)\le2p\log p+O(p)$ | PROVED |
| All paths, $v\downarrow0$ | liminf slope $\ge3+4\pi+4G_{\rm Cat}$ | as above | PROVED lower |
| Straight unit start through first hit, $v=1-1/p$ for integer $p\ge2$ | maximum of the general bounds and $10^{-5}P^2\log P$ | $U_2$ | PROVED, units $T_{\rm path}/d$ |
| Straight unit start, general $v$ | same | no deadline for this restricted class used here | PROVED lower. Time dilation in round 2 can change the initial speed. |

## HEURISTIC selection and tests

1. Common alignment of all distant labels on a long interval under a quadratic budget, 90%. The steering energy of one label selects the interval. Many other labels with disjoint bad times are the test. Would impose a new constraint on C5.
2. A connected distant arc has to lie exponentially close to a uniformly analytic arc, 65%. Contraction in reverse time suggests this. Complex growth or an endpoint fold could spoil it. Would allow continuation past a region of exceptionally accurate alignment.
3. A straight first hit costs more than any fixed multiple of $P^2$, 55%. Its two sides have distinct directions and are exponentially flat. A quadratic construction preserving the straight start refutes it. This could rule out quadratic time for an important class.
4. The same obstruction works unchanged for all first-hit paths, 20%. Winding gives two sides of an excursion but does not give exponential flatness. A curved prefix with no such side defeats this method.

**Tests.** A finite set cannot support continuation across an interval, consistent with [round 4](04-upper.md). The model for a straight start uses the real $P$ and survives changes of heading later. A circular prefix has no justified ray approximation. All uses of an energy budget below allow waiting. When $P$ is modest (5.1) is weaker than the existing inequalities.

## PROVED · An analytic approximation for all paths

Scale space and time by $dP$, writing positions in relative coordinates $X=S-H$ from now on. Use $u=H'$ and the equation $X'=vX/|X|-u$. Put $K=T_{\rm path}/(dP^2)$ in the original units, so the deadline in these scaled units is $KP$. By G2, $K\ge1$ (indeed $(1+2\pi)(1-v)+2v\ge2$), and every surviving range is at most $K$ by closing. Set
$$
 L=P^{1/6},\qquad L\ge10^{12}K^3 . \tag{5.2}
$$
At any time take a compact connected arc of surviving labels, all at ranges at least $1/2$. Reset this time to 0. There is a continuous scalar $q$ on the arc with image a closed interval $J\subset[0,K+1]$ and a map $B:J\to\mathbb R^2$ with the following properties.
* It is $1$-Lipschitz on $J$.
* It has a holomorphic extension to the complex $1/100$-neighborhood of $J$, of norm at most $K+2$ there.
* Each point of the arc satisfies
$$
 |X(0)-B(q)|\le \exp(-L/(4K)). \tag{5.3}
$$
Here $q$ need not be injective. Complex two-vectors use the Hermitian norm and coordinatewise holomorphy.

### A common nearly straight interval

All these labels survive throughout $[0,P/8]$ at range at least $3/8$, since range can decrease at rate at most $1/P$. Write $e=X/|X|$. For each of them,
$$
 \int_0^{P/8}|u-e|^2\le 2\int_0^{P/8}(1-u\cdot e)
 =2\big(\rho(P/8)-\rho(0)+1/8\big)\le3K .
$$
Select one reference. Among the disjoint consecutive blocks of length $2L$ there is one, $[a,a+2L]$, with reference energy at most $96KL/P$, using $\lfloor P/(16L)\rfloor\ge P/(32L)$. Its integral of $|u-e_{\rm ref}|$ is at most $14\sqrt K/L^2$ by Cauchy–Schwarz. Since $|e'|\le |u-e|/\rho$, the reference bearing moves by at most $38\sqrt K/L^2$. With $e_0=e_{\rm ref}(a)$,
$$
 \int_a^{a+2L}|u-e_0|\le100\sqrt K/L=:E_0.
$$
Each label separately has a time in the second half where $|e-e_0|^2\le(6K+4E_0)/L\le10K/L$, by integrating the triangle inequality squared. Since
$(e\cdot e_0)'=-u\cdot(I-ee^\top)e_0/\rho\le |u-e_0|/\rho$,
we have $|e-e_0|^2\le10K/L+6E_0\le10^{-6}/K^2$ on the whole first half, simultaneously for all labels. This does not require a common time of small instantaneous error in the second half.

### Replacing a band by the inverse of a line

Use coordinates $(x,y)$ along $e_0,e_0^\perp$, and write $b=a+L$. On $[a,b]$ each true label has $x>.37$ and $|y|\le.001$. For each value of its $x(a)$, choose an auxiliary solution with that same longitudinal coordinate and terminal $y(b)=0$. It exists. Vary the initial transverse coordinate between $-.01$ and $.01$. Ranges stay above $.35$ by closing in differential form. Since $y'=v y/\rho-u_y$ and $\int|u_y|\le E_0<.001$, the two endpoint choices retain strict opposite signs up to $b$. Use continuity. Any zero-producing choice satisfies $|y|\le E_0$ on the block by backward integration with the positive coefficient $v/\rho$.

For such a choice $x$ stays positive and its range does not exceed $K+1$. Indeed the initial range is at most $K+.01$ and
$$
 \rho'\le 1-x/\rho+|u-e_0|\le y^2/\rho^2+|u-e_0|,\qquad
 \int_a^b v y^2/\rho\le E_0^2
$$
by differentiating $y^2/2$ and using the terminal condition. Use $v\ge1/2$ and $\rho>.35$.

For any two solutions here, with ranges $\rho_i$, the difference $(X_1-X_2)=(h,k)$ satisfies
$$
 (h,k)'=\frac{2v}{\rho_1+\rho_2}(I-ww^\top)(h,k),
 \qquad w=(e_1+e_2)/|e_1+e_2|.
$$
Indeed $e_1-e_2$ is perpendicular to $w$ and the projection of the difference is $(\rho_1+\rho_2)(e_1-e_2)/2$. We have $|w_y|<.01$. Starting with $h=0$, the cone $|h|\le|k|$ is invariant, since
$$
 (k^2-h^2)'=\frac{4v}{\rho_1+\rho_2}(w_x^2 k^2-w_y^2 h^2)
$$
is strictly positive at its nonzero boundary. The difference equation has continuous coefficients even for a merely Lipschitz path. Distinct solutions remain distinct. Inside the cone, $(\log |k|)'\ge(2v/(\rho_1+\rho_2))(.99)\ge1/(4K)$, using $K\ge1$ and $v\ge.9$ by (5.2). This proves uniqueness among the auxiliary choices, and their initial difference from the true label is at most $\exp(-L/(4K))$. Continuity in $x(a)$ follows by compactness of the trial interval, continuity of the flow and uniqueness of the zero.

Take $q$ to be the terminal longitudinal coordinate of the auxiliary solution. It depends continuously on the original label. On $[0,a]$ integrate the auxiliary solution backward. Its distance from the true label cannot increase, by monotonicity of the outward field in forward time. Thus it exists all the way to 0, staying above range $1/4$. Its value there is $B(q)$. Every $q$ in the image interval has such a solution. Backward uniqueness, nonexpansion and (5.3) follow. In particular no coverage of interior $q$ values by extrapolation is being assumed.

### A complex estimate independent of elapsed time

For a fixed $q\in J$, perturb its terminal position to $(q+z)e_0$ with $|z|<1/100$. The complex continuation of normalization is $F(X)=X/\sqrt{X\cdot X}$ using the bilinear dot product and the branch positive at the real reference. In a real orthonormal frame at the instantaneous real position $(r,0)$, write the complex displacement as $(A,B_1)$, of norm at most $r/10$. Set $w_1=B_1/(r+A)$ and $D=(1+w_1^2)^{-1/2}$. Then
$$
 F(r+A,B_1)=(D,w_1 D),\quad |D-1|\le |w_1|^2,\quad
 \operatorname{Re}(D/(r+A))\ge .8/r .
$$
Indeed $|w_1|\le1/9$, the first estimate follows by the binomial series, and $|rD/(r+A)-1|\le (1/81+.1)/.9<.2$. It follows that
$$
 \operatorname{Re}\left(\overline A(D-1)+\overline {B_1}\,w_1D\right)
 \ge (.8-.1/.9^2)|B_1|^2/r\ge0 .
$$
Thus in reverse time the squared Hermitian displacement is nonincreasing. The frame here is used only to evaluate a scalar product, so its derivative never occurs. Since $r\ge1/4$ along the reference, the smallness premise persists. Holomorphic dependence follows by local Picard iteration in absolute positions using continuous $H$ and continuation on this finite interval. The square root can be taken principal since the squared argument stays in the right half-plane. The complex increments are at most $1/100$. These discs agree on overlaps by real uniqueness and the identity theorem. This proves the extension and its stated bound.

Continue to [the straight-start obstruction, constants and log](05a-straight.md).
