# Round 18B · A rapid oscillation on a slowly turning axis

**PROVED.** The following preparation gives, in suitable variables, a planar autonomous equation with a remainder $O(\exp(-c/\epsilon^3))$. The power **three** is important. Direct bounded-field averaging in the original clock would not give it. Constants, including domain sizes and thresholds on small parameters, are absolute and not computed. Real and complex neighborhoods in this part are fixed independently of $\epsilon$ unless explicitly shrunk.

Use target speed $V=1-1/p$. Start this part at some prescribed instant, with a positive length $D_0$. In elapsed physical time $t$ write
$$
 D=D_0+Vt,\quad \tau=\log(D/D_0),\quad
 s=\epsilon^2\tau,\quad h=\epsilon^3,\quad \eta=s/h,\quad
 \mu_0=\epsilon^{-2}.
$$
Here $0<\epsilon\ll1$. In fixed axes set $a=1/4$, $b(\eta)=\epsilon a\sin\eta-\epsilon^2a^2/8$, $e_1=(1,0)$. Harry follows
$$
 H=O+D\,\mathcal R_{\sigma s}\, b(\eta)e_1, \tag{18.5}
$$
where $\mathcal R$ denotes rotation, $O$ is chosen to agree with the starting position and $\sigma$ is a bounded real constant chosen below. A common rotation of all these axes is also allowed. His speed is at most
$V(|b|+|\sigma|\epsilon^2|b|+a)\le V$
for small $\epsilon$. In particular no positive range can disappear in this part.

For a target use $\mathcal R_{-\sigma s}(S-O)/D=r e_\theta$ with $e_\theta=(\cos\theta,\sin\theta)$, $y=r-1$. The exact equations with a dot denoting $d/ds$ are
$$
 \dot\theta=-\sigma+\frac{b\sin\theta}{\epsilon^2 r\,l},\qquad
 \dot y=-\mu_0 y+\epsilon^{-2}\left(\frac{r-b\cos\theta}{l}-1\right),\qquad
 l=(r^2-2rb\cos\theta+b^2)^{1/2}. \tag{18.6}
$$
These follow by projection on $e_\theta,e_\theta^\perp$. Use the analytic branch $l=r$ at $b=0$ near real angles and $y=0$. Write $L_0=\operatorname{diag}(0,-\mu_0)$, $Z=(\theta,y)$ and $\dot Z=L_0 Z+F(Z,\eta)$. The periodic part has norm $O(\epsilon^{-1})$ on fixed complex neighborhoods of the two real angle circles $\theta,\eta$ and a fixed disc about $y=0$. Here and below the same estimates hold for $\sigma$ in a fixed bounded complex neighborhood of the relevant real parameters. Its mean in $\eta$ is bounded, and
$$
 \langle F_1\rangle(\theta,0)=
 f_*(\theta)-\sigma+O(\epsilon),\qquad
 f_*(\theta)=\tfrac{a^2}{2}\sin\theta\,(\cos\theta-1/4).
 \tag{18.7}
$$
Indeed $1/l=1/r+b\cos\theta/r^2+O(b^2)$ and the linear term cancels in $(r-b\cos\theta)/l$. The mean of the order $\epsilon^{-1}$ term vanishes.

## An averaging proof with the large radial rate kept exactly

We show that there is a periodic analytic change $Z=\Psi(W,\eta)$ with $\Psi-\mathrm{id}=O(\epsilon^2)$, including any fixed number of state derivatives on slightly smaller domains, such that
$$
 \dot W=L_0W+(\mathcal F(W),\mathcal G(W))+\mathcal E(W,\eta),\qquad
 \|(\mathcal F,\mathcal G)-\langle F\rangle\|\le C\epsilon,\qquad
 \|\mathcal E\|\le C e^{-c/h}. \tag{18.8}
$$
The constants are independent of the radial rate $\mu_0$. This is a conjugacy with an explicit error term in the vector field, not an assertion of exact reducibility.

Here are details for the analytic estimates. Use the sum over the Fourier modes $k,j$ of $\theta,\eta$ and Taylor degrees $n\ge0$ of $y$, weighted by $e^{u(|k|+|j|)}u^n$ times absolute coefficient, at some sufficiently small fixed $u>0$. Take a maximum or sum over components, and one may take suprema over $\sigma$ in the coefficients. The initial bounds follow by ordinary Cauchy and Fourier estimates on a slightly larger domain. This is a product norm, projections to the mean and complementary modes have norm at most one, and derivatives in state cost $C/d_1$ on decreasing $u$ by $d_1$. For the derivative in $y$ this uses $n(u-d_1)^{n-1}\le u^n/d_1$. Composition with a state displacement of norm at most $d_1/2$ on the smaller domain costs at most the original norm by the binomial and exponential series. The difference from the unshifted value costs at most $C/d_1$ times the original norm times the displacement, by integrating the derivative or by the same series.

Write the current equation as $L_0 Z+A(Z)+B(Z,\eta)$ with $B$ mean zero. Solve
$$
 \partial_\eta U+h(DU\,L_0 W-L_0U)=B(W,\eta),\qquad
 \langle U\rangle=0 .
$$
For the component with linear rate $l_i=0$ or $-\mu_0$ the multiplier on its coefficient $(k,j,n)$ is
$$
 ij+h(-n\mu_0-l_i),\qquad j\ne0,\quad i=\sqrt{-1}
$$
(where the $i$ in $l_i$ indexes the component). Its modulus is at least $|j|$. Thus $\|U\|\le\|B\|$ with **no factor of $\mu_0$**. The term involving $\partial_\eta$ is legitimate on smaller domains by convergence of the differentiated series. All changes respect real values. Substitute $Z=W+hU(W,\eta)$. The new right side apart from $L_0 W+A(W)$ is exactly
$$
 (I+hDU)^{-1}
 \left(A(W+hU)-A(W)+B(W+hU,\eta)-B(W,\eta)-hDU\,A(W)\right).
$$
If $C h\|B\|\le d_1$ for a sufficiently large absolute $C$, this difference has norm at most
$$
 \frac{C h}{d_1}\,\|B\|(\|A\|+\|B\|) \tag{18.9}
$$
after losing $d_1$ of width. Add its mean to $A$, and retain the nonconstant part as the next $B$.

On the first step spend a fixed fraction of the width. Since $h=\epsilon^3$ the result is $O(\epsilon)$, also for the change of mean. On the remaining steps reserve a fixed bound larger by 1 than the resulting mean bound. Choose $d_1=C' h$ with a fixed sufficiently large $C'$ so (18.9) is at most $\|B\|/2$ for $\|B\|\le1$ and this reserved bound. The sum of all new mean corrections is $O(\epsilon)$ and fits the reserve. Perform $\lfloor c'/h\rfloor$ such steps for a fixed small $c'>0$ leaving a fixed positive width. The sum of the state displacements is $O(h/\epsilon)=O(\epsilon^2)$ and the final remainder has the asserted exponential bound. The composition is defined on a fixed smaller domain by the width losses and is uniformly close to the identity. Cauchy estimates give the derivative assertions and the inverse exists on another fixed smaller neighborhood by contraction. This proves (18.8).

For a fully specified version without analytic norm choices, one may take $\lfloor 1/(h\sqrt{\log p})\rfloor$ steps after the first when $h=1/(p\log^2p)$ below, with the same homological equations at each step. This uses less than the available width eventually and gives an error at most
$$
 \exp(-c p(\log p)^{3/2}). \tag{18.10}
$$
We use this rule. Only the weaker error (18.10) is used in what follows. The transformations are defined by the zero-mean solution and the exact update, independently of auxiliary choices of narrower domains.

## The two directions

Write $W=(x,Y)$. Choose $\sigma$ and $A$ so that
$$
 \mathcal F(A,0)=\mathcal F_x(A,0)=0
$$
near the higher of the two local minima of $f_*$ and its value. The minimum is nondegenerate and its value is distinct from the other, as checked by differentiation in [round 14](14-upper.md). In the limiting equations $f_*(x)-\sigma=0,\ f_*'(x)=0$ the derivative matrix in $(\sigma,x)$ is invertible. Uniform holomorphic closeness, including in $\sigma$, on fixed neighborhoods supplies the nearby real solution uniquely in a fixed small ball for all sufficiently small $\epsilon$, by applying contraction to the residual after the inverse limiting linear map. This does not require continuous dependence of the number of steps on $\epsilon$. There is also a next root $B>A$ of $\mathcal F(x,0)$ with derivative strictly negative bounded away from zero. The function is positive between them, with
$$
 \mathcal F(A+u,0)=\alpha u^2(1+O(u)),\qquad 0<c<\alpha<C.
$$
All constants in these assertions are uniform by (18.7) and (18.8). The locations $A,B$ here are roots on $Y=0$. The genuine equilibrium at the second root will be used in [part C](18c-passage.md).
