# Round 26B · A reference pursuit with a logarithmic range coordinate

**PROVED.** Work at target speed $V=1-1/p$ in the usual time units. Write
$$
 L=\log p,\qquad m=\tfrac12-1/L,\qquad z_c=\tfrac14,\qquad
 A=\frac{2e^{-1/4}}{\Gamma(1-m)},\qquad h(s)=A s^{-m}.
$$
Only sufficiently large $p$ will be used. The threshold and constants implicit in estimates in this part are absolute and not computed. The gamma function here is simply the positive integral $\int_0^\infty e^{-t}t^{-m}\,dt$, bounded above and below as $m\to1/2$.

Use a heading with **positive longitudinal motion**, transverse slope $h(s)$ and unit speed, with $s$ the longitudinal coordinate of Harry. Start at $s=1$, set the transverse coordinate to zero there and use $dt/ds=\sqrt{1+h(s)^2}$. We will use this path in axes reversed from those of [part A](26a-control.md) in the longitudinal coordinate and unchanged transversely. For now we construct the exact initial data giving prescribed hits along this path.

Put $\lambda=e^{Lz}$. For real $|z-1/4|\le .1$ there is a relative vector $(w,y)$ at $s=1$ with $w>0,y>0$ leading to exact first contact at $s=p\lambda$. As functions of $z$, these two data extend holomorphically to $|z-1/4|<.1$, with the following **uniform** estimates there:
$$
 w=\lambda+O(L),\qquad
 y=A\Gamma(1-m)\lambda^{1-m}(1+o(1)). \tag{26.4}
$$
Powers here and below use $\log\lambda=Lz$, even on turns around the origin. The parabolic coordinate $q$ of part A, calculated in its own axes from $(-w,y)$, satisfies
$$
 q=Q_p(z):=\frac{y^2}{2w(1+\sqrt{1+(y/w)^2})}
     =e^{2(z-1/4)}+o(1). \tag{26.5}
$$
The square root is the branch near 1. In particular the map $Q_p$ has a holomorphic inverse $Z_p(q)$ on $|q-1|\le .1$, real on real points, and
$$
 Z_p(q)=\tfrac14+\tfrac12\log q+o(1)
$$
with derivatives on any smaller closed disk. For the inverse, on the circle $|z-1/4|=.09$, $|e^{2(z-1/4)}-1|\ge .18-(e^{.18}-1-.18)>.15$. Use Rouché's theorem and the single simple zero for the exponential with the specified range of $q$. This gives a single simple zero for the perturbed equation too. Local analytic inverses agree by uniqueness. The uniform convergence on this disk follows from the limiting equation and the uniqueness of its solution there, by compactness.

## Backward equation at contact

In the positive longitudinal frame write $(w,y)$ for the relative coordinates at any point of the approach and $M=y/w$. The equations before contact are
$$
 \frac{dw}{ds}=-1/p-V B,\qquad
 \frac{dy}{ds}=V(1-B)M-h(s),\qquad
 \frac{dM}{ds}=\frac{M-h(s)}w,\qquad
 B=1-\frac{\sqrt{1+h(s)^2}}{\sqrt{1+M^2}} . \tag{26.6}
$$
They follow by projection, using $dt/ds$ above. The backward solution has $w\to0$, $M\to h(p\lambda)$ at contact. We specify it and its holomorphic extensions explicitly.

Here is a useful regularity argument for the singular endpoint. Use the variable $a=s/p$ and let $b$ denote the hit value of $a$. On a segment $a=b-\xi d$ with $0\le\xi\le1$ and fixed complex $d$, write $w=\xi d\, R(\xi)$ and $f(\xi)=h(p(b-\xi d))$. If $|f|\le H$, $pH^2=o(1)$ uniformly along the segment and the chosen branches are analytic in the parameters, there is a solution with $R=1+O(pH^2)$, $M=O(H)$. It is holomorphic in parameters in the interior of their domains. It is given by the coupled equations
$$
 R=1+\frac{p-1}{\xi}\int_0^\xi B(\eta)d\eta,\qquad
 M=p\int_0^1 t^{p-1}\bigg[f(t\xi)+
 \left(\frac1{R(t\xi)}-1\right)\big(f(t\xi)-M(t\xi)\big)\bigg]dt . \tag{26.7}
$$
In (26.7) use $B=1-\sqrt{1+f^2}/\sqrt{1+M^2}$. The integrals have their continuous values at zero. To solve, for a trial $M$ of norm $\le2H$ determine $R$ from the first equation, then update $M$ from the second. On this ball $B=O(H^2)$ and its Lipschitz constant in $M$ is $O(H)$. Thus $R-1=O(pH^2)$, its Lipschitz constant is $O(pH)$, and the second equation maps the ball into itself with Lipschitz constant $O(pH^2)<1/2$. Uniform iteration proves existence, uniqueness on the ball and the parameter assertion, also at $d=0$. The equations give $M(0)=f(0)$, and differentiation for $\xi>0$ gives (26.6). The construction is consistent under restriction to a shorter segment, by rescaling $\xi$ and uniqueness. For a real forward-facing approach $w>0$ up to contact. This verifies the endpoint using the equation strictly before contact.

## Estimates on a complex radial path

First integrate back with $s=\lambda t$ for $p\ge t\ge1$, using the log $Lz+\log t$. Throughout the complex $z$ disk let $R_0=|\lambda|$, so $p^{.15}\le R_0\le p^{.35}$. On $p/2\le t\le p$ apply (26.7) with $b=\lambda,d=\lambda/2$ and $H=C(R_0p)^{-m}$. Here $pH^2=O(1/R_0)$ because $(pR_0)^{2/L}$ is bounded. We obtain
$$
 w/\lambda=(1-t/p)(1+O(1/R_0)),\qquad |M|\le C(R_0p)^{-m}.
$$

For $1\le t\le p/2$ we claim
$$
 w/\lambda=1-t/p+O(L/R_0),\qquad |M|\le C(R_0t)^{-m}. \tag{26.8}
$$
Indeed while the first error is at most $.1$, the coefficient $\lambda/w$ has real part at least $1/2$ and modulus at most 3. Integrate $dM/dt=(\lambda/w)(M-h(\lambda t))$ backward. The earlier endpoint term is bounded by $C(R_0p)^{-m} e^{-(p/2-t)/2}$ and the integral by $3A(R_0t)^{-m}\int_0^\infty e^{-u/2}\,du$. This proves the $M$ estimate. It gives $|B|\le C(R_0t)^{-2m}$, whose integral in $t$ is $O(L/R_0)$. Integrating the first equation of (26.6) closes the bootstrap. Analytic ODE dependence for fixed real $t$ now gives holomorphy on this whole part.

At $t=1$ one has
$$
 y(\lambda)=A\lambda^{1-m}\left(\int_1^\infty e^{-(t-1)}t^{-m}dt+o(1)\right).
$$
Indeed $M$ is given by the backward integrating factor just used. On any fixed compact $t$ interval the coefficient $\lambda/w$ tends uniformly to 1 and $h(\lambda t)=A\lambda^{-m}t^{-m}$. The tail after dividing by $\lambda^{-m}$ is bounded by a constant times the tail of $e^{-(t-1)/2}$, and $w(\lambda)/\lambda\to1$. Here $y(\lambda)$ denotes the value at $s=\lambda$.

## Continuing to a common real start

Use the segment in the log coordinate $s=\exp(u Lz)$ from $u=1$ down to 0, with that value of the logarithm. The integral of $|ds|$ is at most $C R_0$ and the integral of $|s|^{-\gamma}|ds|$ at most $C\int_1^{R_0} t^{-\gamma}dt$ for $\gamma\ge0$, since $|z|/\operatorname{Re}z$ is bounded. The square root of $1+h(s)^2$ with its positive real values has a bounded holomorphic determination along this path and
$$
 |\sqrt{1+h(s)^2}-1|\le C|s|^{-2m}.
$$
For example $A<1$ for large $p$ since $\Gamma(1-m)\to\sqrt\pi$ and $2e^{-1/4}<\sqrt\pi$. Thus $|h(s)|\le A<1$ with a fixed margin.

While $|w/\lambda-1|\le .2$, integrate the third equation of (26.6) on the path, using $|1/w|\le2/R_0$ and Gronwall. It gives $|M|=O(R_0^{-m})$. Therefore
$$
 \int |B|\,|ds|\le C L,\qquad w=\lambda+O(L)
$$
by integrating from $s=\lambda$, since $R_0/p<1$. This closes the bootstrap. The same holomorphic dependence argument works here with $u$ real. The coefficient $V(1-B)/w$ of $y$ in the second equation differs from $1/\lambda$ by a function with arclength integral $O(L/R_0+1/p)$ on this path, including every subpath. Its replacement by $1/\lambda$ therefore costs $o(R_0^{1-m})$ in the terminal value at $s=1$ by the integrating factor and the bound on the integral of $|h|$. We obtain
$$
 y(1)=e^{-(\lambda-1)/\lambda} y(\lambda)
       +A\int_1^\lambda e^{-(s-1)/\lambda}s^{-m}ds+o(R_0^{1-m}).
$$
The path of the integral is the reverse of the one just specified. Substitute $t=s/\lambda$. A primitive of $e^{-t}t^{-m}$ on the logarithmic cover is
$\sum_{j\ge0}(-1)^j t^{j+1-m}/(j!(j+1-m))$.
Its value at $t=1/\lambda$ on the chosen sheet is $O(R_0^{-(1-m)})$. The value at the upper endpoint is the real integral from zero to one. Combining both parts yields (26.4) and hence (26.5). No nonreal trajectory is used as a physical control.

For real $z$ both continuations have $w>0$, including the real segment $s\in[1,\lambda]$, and give precisely a physical approach. Its terminal data vanish continuously at $s=p\lambda$. This both constructs the family and verifies its hits.

## What this achieves

The reversal has an almost parabolic incoming family. Its parabolic coordinate $q$ varies on a fixed interval as the intended hit parameter varies over a **polynomial ratio of ranges**. This permits the analytic steering of part A. The need for an exact sweep stable under errors of size $\exp(-Cp)$ is addressed in [part C](26c-stability.md).
