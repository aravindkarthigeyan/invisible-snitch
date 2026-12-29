# Round 30A · An exact extension criterion using moments

**PROVED.** Let $p\ge2$ be an integer, $V=1-1/p$, $0<a<b\le1$. At the start of the sweep put Harry at the origin. Suppose the required relative positions are on the graph $(x,f(x))$ for $a\le x\le b$, $f\in C^{p+3}([a,b])$. This includes arbitrary subsets of this graph. Write
$$
 L(x)=x^{p-1}f(x),\quad h(x)=L^{(p)}(x)/p!,\qquad
 \mathcal B_y(P)=\frac{1}{p!}\sum_{j=0}^{p-1}(-1)^j
    P^{(j)}(y)L^{(p-1-j)}(y)
$$
for test polynomials $P$ of degree less than $p$. Use the two numbers
$$
 H=\max_{0\le j\le3}\|h^{(j)}\|_{\infty,[a,b]},
 \qquad
 N=\sup_{\deg P<p,\ \|P\|_{\infty,[0,a]}\le1}|\mathcal B_a(P)|.
$$
These measure local variation after the order-$p$ transform and the boundary moments required from the empty interval. Throughout, constants denoted $C$ are absolute, uncomputed, and may increase from line to line.

There is an extension $\widetilde f$ on $[0,2]$ with $\widetilde f(0)=0$ and $\widetilde f=f$ on $[a,b]$, such that the transformed field
$$
 i(x)=\frac{1}{p!}\partial_x^p(x^{p-1}\widetilde f(x))
$$
has
$$
 \boxed{\displaystyle \|i\|_{C^3([0,2])}\le C p^{16} a^{-3}(H+N/a).} \tag{30.1}
$$
Conversely every such extension with classical transform and vanishing derivatives of $x^{p-1}\widetilde f$ through order $p-1$ at zero has $\|i\|_{C^3}\ge\max(H,N/a)$. In particular the cost of the extension in this norm is characterized to within a polynomial factor in $p,1/a$. If the right side in (30.1) is sufficiently small absolutely, the sweep of [round 28A](28a-uniform.md) gives one fixed path of duration at most $2p$ catching the required points exactly.

## Moment matching

For every test polynomial, direct differentiation telescopes to
$$
 (\mathcal B_y(P))'=P(y)h(y).
$$
Consequently the extension requires
$$
 \int_0^a P(t)i(t)\,dt=\mathcal B_a(P)\qquad(\deg P<p). \tag{30.2}
$$
Indeed integrate the derivative starting with all boundary terms zero at 0. This proves the necessary bound. Conversely take any real $i\in C^3([0,2])$ satisfying (30.2) and agreeing with $h$ on $[a,b]$. Put
$$
 \widetilde L(x)=p\int_0^x(x-t)^{p-1}i(t)\,dt,\qquad
 \widetilde f(x)=\widetilde L(x)/x^{p-1}
$$
with continuous value 0 at zero. Then $\widetilde L^{(p)}=p!i$ and its lower derivatives vanish at zero. Its boundary functional at $a$ agrees with that of $L$ on all test polynomials. Testing with $(t-a)^j$ proves equality of all derivatives of order $0$ through $p-1$ at $a$. The equal $p$th derivative on $[a,b]$ now proves exact equality throughout.

## A bounded polynomial representative

On $[0,a]$ take the cubic Taylor polynomial $h_0$ of $h$ at $a$, with derivatives through order three bounded by $C H$ there. The remaining functional
$$
 \mathcal R(Q)=\mathcal B_a(Q(\cdot/a))/a-\int_0^1 Q(t)h_0(at)\,dt
$$
on polynomials of degree less than $p$ has norm at most $C(H+N/a)$ for the uniform norm on $[0,1]$. Give this space the inner product with weight $w(t)=(1-t)^4$. It is positive definite. There is a unique polynomial $U$ of degree less than $p$ with
$$
 \int_0^1 Q(t)w(t)U(t)\,dt=\mathcal R(Q)
$$
for all such $Q$, by solving the finite Gram system.

We record the norm estimate explicitly. For any polynomial $Q$ of this degree,
$$
 \|Q'\|_\infty\le C p^2\|Q\|_\infty,\qquad
 \|Q\|_\infty\le C p^5\left(\int_0^1 w Q^2\right)^{1/2}. \tag{30.3}
$$
For the first estimate map $[0,1]$ to $[-1,1]$ and normalize the supremum to one. At a complex point $z$ of distance at most $r\le1$ to $[-1,1]$, write $z=(\zeta+\zeta^{-1})/2$, $|\zeta|\ge1$. The bound on the polynomial there is $|\zeta|^{p-1}$ by the maximum principle outside the unit disk after dividing by $\zeta^{p-1}$. Also $|\zeta|+|\zeta|^{-1}=|z-1|+|z+1|\le2+2r$, so $\log|\zeta|\le\sqrt{2r}$. Use Cauchy with $r=p^{-2}$ and scale back. In particular in distance $\theta\le1/2$ from $[0,1]$ we have the bound $\exp(2p\sqrt\theta)\|Q\|_\infty$. For the second estimate of (30.3), on an interval of length $c/p^2$ at a maximum of the modulus, $|Q|\ge\|Q\|_\infty/2$ by the first estimate, for an absolute $c>0$. This interval has weight integral at least $(c/p^2)^5/5$, proving the claim.

Taking $Q=U$, (30.3) gives
$$
 \|U\|_\infty^2\le Cp^{10}\mathcal R(U)\le Cp^{10}(H+N/a)\|U\|_\infty.
$$
Take $i(x)=h_0(x)+w(x/a)U(x/a)$ below $a$. This realizes (30.2) and joins to $h$ through three derivatives by the fourth-order zero of the weight. Three differentiations cost at most $C p^6/a^3$ in sup norm by (30.3) applied at degree $p+3$. Above $b$ take the cubic Taylor polynomial at $b$. This proves (30.1).

The quotient defining $\widetilde f$ is smooth near 0 because $i$ there is polynomial, and has $p+3$ continuous derivatives everywhere else by the integral. It is therefore a valid input to the uniform sweep. The chosen extension uses only the initial data and a linear system. It does not require any extra information from a target during the motion. It also works when only the endpoints of the required interval are occupied, although in that case [round 4](04-upper.md) gives different and often better control.

Continue to [a complex sufficient condition](30b-domain.md).
