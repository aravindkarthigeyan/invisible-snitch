# Round 5 · Applying the analytic estimate to the two strands

**PROVED, continued from [the general estimate](05-lower.md).** Continue to use $P=1/(1-v)$, $L=P^{1/6}$, $K=T_{\rm path}/(dP^2)$. To prove (5.1) suppose $K<10^{-5}\log P$. Since $K\ge1$, $\log P>10^5$. These hypotheses imply (5.2) and $L\ge 10^{12}K^3$ with ample margin. For example for $x=\log P\ge 10^5$, $x/6\ge 12\log10+3\log x$ by the value and derivative at and above $10^5$.

## Two long portions exponentially close to distinct lines

At the first hit use [the exact straight formula](02-upper.md) with $p=P$, $n=2P-1$. Its real derivation used only real powers of positive quantities and the square-root ODE. In particular no integrality is needed. In the current units of $dP$, on the two strands we have
$$
 x^2=1-2Pz^n,\qquad
 \rho=\frac{2z(1-z^n)}{1-2Pz^n+n z^{n+1}},\qquad
 \beta=2\arctan(x/\sqrt n),
$$
where $\beta$ is measured from the backward axis. Use the connected compact subarc with $z\ge1/3$, which passes through the original antipode. Its radii are at least $1/2$ since the radius is increasing in $z$ as seen from the derivative in round 2, and at $1/3$ the denominator is at most 1. In particular the estimate (5.3) applies. The two closed portions $1/3\le z\le 2/3$ have radii differing from $2z$ by at most $e^{-P/2}$ and bearing differing from $\pm\beta_0$, $\beta_0=2\arctan(1/\sqrt n)$, by at most $e^{-P/2}$. Indeed the errors are each at most $20P(2/3)^n$, using $2P(2/3)^n<1/2$, $1-\sqrt{1-y}\le y$, and the Lipschitz bound for arctangent. This is $\le e^{-P/2}$ on the indicated range of $P$, since $2\log(3/2)>.8$ and $\log(30P)<.3P$.

Let $N_+$ be a unit normal to the positive-side line and $f(q)=N_+\cdot B(q)$. It is holomorphic on the $1/100$ tube with bound $M=K+2$. The image in $q$ of the positive portion contains a closed subinterval of length $1/2$ since $B$ is 1-Lipschitz and its endpoint positions are within the error (5.3) of points separated by more than $.6$. On this entire subinterval
$$
 |f|\le 2 e^{-P/2}+e^{-L/(4K)}\le M e^{-L/(8K)}.
$$
On the negative portion some $q_-$ satisfies
$$
 |f(q_-)|\ge\frac{1}{4\sqrt P}.
$$
In fact $\cos\beta_0=v$ and $\sin\beta_0=\sqrt{1-v^2}$, so $\sin(2\beta_0)\ge 1/\sqrt P$. Use $\rho\ge1/2$ and subtract the two errors. They sum to $<1/(4\sqrt P)$ since $L/(4K)>\log(100P)$ for $\log P>10^5$ and $K<10^{-5}\log P$ (again compare values and derivatives for $e^{x/6}$ versus $4x(x+\log100)$).

## Quantitative continuation

Here are details to keep track of the constants. Normalize $f$ by $M$. Center a disc of radius $h=1/200$ at the midpoint of the small-value interval. If a holomorphic function is bounded by 1 on the disc and by $e^{-A}$ on the real diameter in question, it is bounded by $e^{-A/2}$ on the concentric disc of radius $h/8$. To see this after rescaling to radius 1, in the upper half-disc use
$$
 w(z)=\frac{2}{\pi}\arg\frac{1+z}{1-z}.
$$
This is harmonic, 0 on the open diameter and 1 on the open semicircle. The log modulus is bounded above by $-A(1-w)$ by the maximum principle. The endpoints can be handled by continuity of the function and its diameter bound there, since $0\le w\le1$. For $|z|\le1/8$, the argument is at most $2\arctan(1/7)<\pi/4$. Reflect the argument to the lower half. Here $A=L/(8K)$.

Set $r=h/8=1/1600$. Along $J$ step with increments at most $r$ toward $q_-$. At a center where the bound on the $r$ disc is $e^{-A'}$, the bound on the $2r$ disc is $e^{-A'/2}$ by the three-circles inequality at radii $r,2r,4r$. This also follows by comparing log modulus to the harmonic function affine in log radius on the annulus. This covers the next $r$ disc. At most $1600(K+1)+1\le3201K$ steps suffice. Consequently
$$
 \frac{L}{16K}\,2^{-3201K}\le \log(4M\sqrt P).
$$
This is impossible. For $x=\log P>10^5$ the left side is at least $e^{x/8}/(16x)$ since $1/6-.03201\log 2>1/8$. The right side is at most $x$ since $M\le x+2$, and $e^{x/8}>16x^2$ by direct value and derivative comparison on this range. Thus (5.1) holds for all $0<v<1$ in the stated class.

## Checks, failures and next directions

**PROVED corollary.** If a path with this prefix brought the entire surviving set onto one positive ray at ranges $O(dP)$ by time $O(dP^2)$ uniformly near one, one straight leg would give $O(dP^2)$ total time, a contradiction. In particular this restricted version of C5 fails. The result includes the case of earlier partial captures, since the final chase only needs to catch the survivors.

**Limits of the argument.** The analytic approximation uses a fixed compact connected arc still at positive range. It does not assume the ordering of the later hits, nor smoothness of Harry's path. In the application the endpoints of this arc are ordinary surviving labels, away from the singular contact. The long nearly straight interval is found by averaging, not assumed as a feature of the path. A common small angular deviation by itself would give only a small constant error. It is the backward shooting with equal initial longitudinal coordinate that gives exponential accuracy. For a curved first approach the two exponentially flat portions have not been established. Mere closeness to a line by an unspecified $o(1)$ does not pay for continuation into the other strand. The coefficient in (5.1) was chosen for a simple comparison and is very small.

**HEURISTIC ranking.**

1. The analytic estimate yields a superquadratic lower bound for every path, 55%. An arbitrary pre-contact arc may retain two distinct analytic limits on its sides. A curved first approach compatible with one uniformly analytic continuation would defeat this method. This would rule out unrestricted C5.
2. C1, an exponential upper bound, 50%. An adapted preparatory turn could eliminate the high-frequency residual. The monomial argument alone fails. A superexponential lower bound refutes it.
3. C3, a cubic lower bound, 40%. A quantitative obstruction to repeated turning or to the analytic approximation might force a full extra power. An $o(P^3)$ construction refutes it.
4. A sharp first-order small-speed upper bound with coefficient $3+4\pi+4G_{\rm Cat}$, 60%. The stationary-optimal tour fixes the lower coefficient. An unavoidable opening or closing delay of order $v$ would increase it.
5. C2, exponential order of $\log(T/d)$ in the sense $\log(T/d)=\Theta(P)$, 25%. A polynomial strategy or a necessary extra logarithm in the exponent would refute it.

**Missing lemma.** For arbitrary pre-contact dynamics, find a macroscopic subarc with quantitative analytic incompatibility comparable to that of the straight hairpin. A possible test is pulling the analytic curve backward onto the two sides of an interior disk protected by winding. Next return to upper bounds.
