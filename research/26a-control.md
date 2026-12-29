# Round 26A · Steering an analytic graph by a weak transverse velocity

**PROVED.** The following steering result works in a small but fixed chart. Its constants trade sharpness for transparency. The controls are finite and explicitly specified. Only the input-output error is approximate. This result does not equate approximate and exact capture.

In this part normalize by the **target speed** $V=1-1/p$, $p\ge2$, and use any common distance unit, so the target speed is 1 and Harry's allowed speed is $1/V$. Use real coordinates
$$
 q=(r+x)/2,\quad w=y/(2q),\qquad
 (x,y)=q(1-w^2,2w),\qquad r=q(1+w^2),\qquad
 B=w e^{w^2/2}
$$
for the relative vector $(x,y)$ near the positive ray. For complex variables near it use the local holomorphic chart with the same formulas, the branch of $w(B)$ through zero. This inverse exists on $|B|<.2$, with $|w|\le2|B|$, by solving $w=B e^{-w^2/2}$ on $|w|\le.3$ by contraction.

Let $n$ be a sufficiently large integer with $n\ge p$ and $G$ real on real points, holomorphic and bounded by $.05$ on $|q-1|\le .1$. For **any** initial data, including holomorphic families, with
$$
 |q-1|\le10^{-8},\qquad |B|\le e^{-120n},
$$
there is one prescribed path of duration $100n$ giving
$$
 |q_{\rm out}-q|\le e^{-160n},\qquad
 |B_{\rm out}-G(q)|\le e^{-5n}. \tag{26.2}
$$
The numerical size threshold for $n$ is not computed. The path depends on $G,n$ only. A holomorphic input family on any domain satisfying these bounds has holomorphic output satisfying them on that domain. In particular $G$ may depend on $n,p$ subject to the given uniform conditions. All real trajectories in the result avoid contact throughout.

## Exact equations

Use Harry velocity $(1,h(t))$. In the coordinates above, differentiating the ODE gives
$$
 q'=-\frac{hw}{1+w^2},\qquad
 w'=\frac{w+h(w^2-1)/2}{q(1+w^2)},\qquad
 B'=\frac Bq+\frac h{2q}e^{w^2/2}(w^2-1). \tag{26.3}
$$
These formulas include the changes of longitudinal position during the pulses. For example $2q'=r'+x'= -h y/r$. The first two right sides recover both original velocity components by differentiating $(x,y)$. With $h=0$ the last equation is exactly linear and $q$ is constant.

## Choice of the pulses

Denote the initial $q$ by $Q$. Write $z=e^{-1/Q}$, $z_*=e^{-1}$. First linearize at the straight state, using $b'=b/Q-h/(2Q)$ with $b(0)=0$. Apply $h_j$ on $[j,j+1)$, $0\le j<n$, then zero until $100n$. Thus
$$
 e^{-100n/Q} b(100n)=-\tfrac12(1-z)\sum_{j<n}h_j z^j .
$$
Use as that polynomial the Taylor polynomial of degree $n-1$ about $z_*$ of
$$
 \Phi(z)=\frac{-2z^{100n}}{1-z}\,G(-1/\log z),
$$
re-expanded in powers of $z$. These coefficients are real. This specifies every pulse. On $|z-z_*|\le .005$, $|\log z+1|\le .015$ by the log series, so $\Phi$ is holomorphic there, in the supplied $G$ chart. The modulus is at most $e^{-98n}$ since $z_*+.005< e^{-.98}$ and the prefactor is below 1. By Cauchy and the binomial theorem,
$$
 \sum_{j<n}|h_j|\le e^{-98n}\sum_{a<n}\left(\frac{1+z_*}{.005}\right)^a
 \le e^{-92n}.
$$
These velocities have norm at most $1/V$ since $|h_j|\le 1/p$ and $(1-1/p)^2(1+1/p^2)\le1$. For the specified inputs $|z-z_*|\le 2\cdot10^{-8}$ and $|1/Q|\le1.000001$. Thus the Taylor remainder is at most $2e^{-98n}(4\cdot10^{-6})^n$ and
$$
 |b(100n)-G(Q)|\le e^{-9n}
$$
eventually. In particular the potentially large amplification of the linearized control has already been priced.

## Controlling the nonlinearity

On $[0,n]$ bootstrap $|q-Q|\le e^{-160n}$ and $|B|\le e^{-88n}$. Under these bounds $|w|\le2e^{-88n}$,
$$
 |q'|\le4 e^{-180n},\qquad
 |B'|\le 1.01|B|+2e^{-92n}.
$$
Integration gives the strict bounds $|q-Q|\le4n e^{-180n}$ and $|B|\le e^{-90n}$ for large $n$, preventing a first failure. In (26.3) the error in the last right side from $B/Q-h/(2Q)$ is at most $e^{-240n}$ for large $n$. Indeed the longitudinal error contributes $O((|B|+|h|)n e^{-180n})$ and the nonlinear change in the last factor is $O(|h||w|^2)$. All constants in these two estimates are absolute and not computed. Variation of constants with the original possible nonzero input $B$ now yields
$$
 |B(n)-b(n)|\le e^{-118n}.
$$

On the remaining interval $q=q(n)$ and $B$ grows by the exact exponential. At time $100n$ the error due to $B(n)-b(n)$ is at most $e^{-18n}$, and the relative error in the exponential is bounded by $O(n^2 e^{-180n})$ since $|q(n)-Q|\le4n e^{-180n}$. The reference terminal value is bounded by $.05+e^{-9n}$. Hence (26.2) follows. For complex data the modulus under this last exponential is nondecreasing because $\operatorname{Re}(1/q(n))>0$. The computed endpoint bound is less than $.1$, so the inverse $w(B)$ and the whole continuation are legitimate. In these coordinates $r=q(1+w^2)$ stays away from zero. For real inputs this proves the absence of contact and validity of the original pursuit equation.

## Scope

The coefficient bound alone would be insufficient to control the forward dynamics. The nonlinear estimates use both early support of the pulses and the *exact* final exponential, valid until the final data of interest. The new transverse profile can have fixed size as $p$ increases. Only the tiny corrections in the initial heading were exponentially small. The lemma supplies no uniform accuracy for an arbitrary holomorphic $G$ supported on a narrowing chart.

Continue to [the application and reduction](26-upper.md).
