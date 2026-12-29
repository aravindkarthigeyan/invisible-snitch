# Round 18D · Landing away from the first real target

**PROVED.** Continue [part C](18c-passage.md). In the formulas below we work both with the exact output $(\ell,R)$ and the autonomous comparison output $(\ell_0,R_0)$. The latter formulas describe an auxiliary graph only. The actual prescribed path is the same in both calculations. Constants in bounds and thresholds are absolute and not computed. Let
$$
 F=(p^{2/3}L^4)^p,\quad n=2p-1,\quad W=p^{10} D_0 e^{\mu_0 S_*}.
$$

## A retreat with the virtual direction kept fixed

Wait $W/V$, and run at speed $V$ opposite to $\theta_e$ for $WF/(2V)$. In the angle convention of part C take $u=e^\ell,\ g=p^{-10}R$. From the exact retreat identities (10.3) the outgoing half-angle tangent $T$ measured **from $\theta_e$**, and radius $WF\,b$, satisfy
$$
 D=\frac{1+u^2}{1+g}+\frac{1-u^2(\log F+\log D)}{F},\qquad
 T=\frac{u}{\sqrt F\sqrt D},\qquad
 b=1+\frac{1+g}{F}\left(1-\frac{u^2}{1+u^2}(\log F+\log D)\right).
$$
Here $D$ is a new variable near 1. The exact formula is evaluated on a $c p^{-J}$ tube in $q$, and the auxiliary one on a $c\Delta$ tube. The equation for $D$ has a unique holomorphic choice near 1 by contraction, with $D-1=O(p^{-10})$ and $|b-1|\le C/F$, since $|u|\le e^{-c m}$. These estimates hold on both tubes for their respective functions. Differences on the narrow tube, including the difference of $\log T=\ell-\tfrac12\log F-\tfrac12\log D$, are bounded by $\exp(-c pL^{3/2})$ by (18.14) and the contraction bound.

## A prescribed run without an occupied anchor

Run at unit speed along $\theta_e$ for time $p WF$. This time is chosen using the virtual radius $WF$ and does not require any incoming radius to equal it. Every real $T$ is positive, so the straight equations have strictly positive range. The terminal equation (2.5) may be used **separately for each $q$**. Put $\chi=1/b-1$. Then with $K=\sqrt{n(1+\vartheta)}$ its equations read
$$
 \lambda=\exp\left(\frac{\log T-\tfrac12\log n-\tfrac12\log(1+\vartheta)}p\right),\qquad
 \vartheta=\frac{(n+1)T^2/n+(1+T^2)\chi}{\lambda}. \tag{18.15}
$$
Indeed $T=K\lambda^p$, and $(1+\vartheta)\lambda^n=T^2/(n\lambda)$. No removable division at zero is needed. With $\lambda_*=F^{-1/(2p)}$, the quotient $\lambda/\lambda_*$ is $1+O(m/p)$ on $|\vartheta|\le1/4$ on each tube. Thus the right side is $O(p/F)$ and is a strict contraction there for large $p$. Its fixed point gives the physical solution at real inputs since $0<\lambda<1$ and the straight-run clock is strictly monotone. This argument includes the auxiliary map. It is essential to use the unwrapped holomorphic logarithm determined in part C. A branch cut applied directly to $T$ in the wide tube could destroy (18.15).

Rotate to the axis with outgoing half-angle tangent $\sqrt n$ and divide coordinates by $2p WF\lambda_*$. The exact formula of [round 2](02a-landing.md) now gives
$$
 (X,Y)=\frac{\lambda}{\lambda_*}\frac{b}{1+T^2}\left(
 \frac{(K^2-1)(n-1)+4\sqrt n K}{(n+1)^2},
 \frac{2(\sqrt n K+1)(K-\sqrt n)}{(n+1)^2}
 \right).
$$
Write $X_0,Y_0$ for the comparison version. In the respective complex tubes we have
$$
 X=\exp\left(\frac{\ell-\tfrac12\log n-\tfrac12\log D}{p}\right)+O(p^2/F),\quad
 |Y|\le C p^2/F,\qquad
 |X-X_0|+|Y-Y_0|\le e^{-c p L^{3/2}}
 \ \text{on the narrow tube}. \tag{18.16}
$$
For the difference use the two fixed-point equations above with contraction constants less than $1/2$. The expressions for $T$ and $\lambda/\lambda_*$ have bounded derivatives in the log inputs on segments joining the two values. The differences in the parenthesis cost at most polynomial factors. These factors are absorbed by decreasing $c$.

## Inverse coordinates and the real control

By Cauchy applied at a smaller width and (18.13), the real part of $-X_0'$ is bounded below by $c m/p$ and $|X_0'|\le C m/p$ on the wide tube of reduced constant width. For example the $\log D$ derivative contributes $O(p^{-10}/(p\Delta))$ there. The same bounds hold for $X$ on the reduced narrow tube by the difference estimate, since the widths are polynomial. Both $X,X_0=1+O(m/p)$. Set $b_*=\max_{I_q} X$, using the exact graph for this common normalization. Replace both pairs $(X,Y)$ by their quotients by $b_*$. The exact horizontal interval is now $J_*=[b_{\rm left},1]$ with $b_{\rm left}>1/2$ for large $p$.

Integrating the real-part derivative bound on line segments gives injectivity on each convex tube, and a lower Lipschitz bound $cm/p$ there. A disc of radius $r_0$ in the parameter tube maps over a disc of radius $c r_0m/p$ about the center image, by the argument principle on a slightly smaller disc. Therefore, for an absolute $c'>0$ sufficiently small and a fixed integer $J'>J+3$ sufficiently large, take
$$
 \rho=c' m\Delta/p,\qquad r=p^{-J'}.
$$
The normalized comparison graph $Y_0(X_0^{-1}(x))$ is holomorphic on the $4\rho$ tube of $J_*$, the actual graph on its $4r$ tube. The exponentially small difference of the image endpoints is harmless, using (18.16) at the same real parameters. On the narrow tube the inverse parameters differ by at most $\exp(-c p L^{3/2})$ by evaluating the comparison map at the exact inverse, applying (18.16) and the lower Lipschitz bound. A derivative estimate for $Y_0$ there via the wider tube now gives
$$
 \text{comparison height}\ \le C p^2/F,\qquad
 \text{modulus of the graph difference}\ \le \exp(-c p L^{3/2}).
$$
The heights on complex neighborhoods are bounded in modulus.

Use (18.4) with these two height bounds. In fact
$$
 \rho^{-1}=O(p^{2/3}L^{10/3}),\qquad
 \frac{Cp^2}{F}(C_1/\rho)^{p+1}=\exp(-\tfrac23 p\log L+O(p)),
 \qquad
 e^{-c pL^{3/2}} (C_1/r)^{p+1}\le e^{-c' p L^{3/2}} .
$$
For the middle estimate the $O(p)$ in the exponent can be read as an upper estimate. The sum is less than $C_0^{-p}$ eventually. Extend the two functions by their own cutoffs and use the exact unit-speed sweep in [part A](18a-real.md). The extension equals the exact graph at every real label, and the time to catch all in physical units is at most $2p\cdot 2p WF\lambda_* b_*$. In particular the choice to have no real target at the virtual anchor is consistent throughout.

## Quantifiers and cost

All lengths and angles in these steps are computed from the full prescribed input circle before any motion. Only the comparison equation was used for continuation estimates. The physical oscillation is exactly (18.5). The cuts, including the two widths, may be chosen by a deterministic mathematical rule without knowing any analytic constants. For example, form the two real graph functions by local continuation from their respective real parameter intervals. Test dyadic widths about $J_*$ for continuation to the required real neighborhoods, validity of the cutoffs, and the norm bound on $i$ in part A. For an absolute-constant-free rule one can require $\|i\|_\infty+\operatorname{Lip} i\le(\log p)^{-p/4}$ instead and search the two dyadic indices by increasing sum. Rounding the widths in the proof down by factors at most 2 still gives this stronger bound eventually. The smallness in part A then holds. This specification involves exact functions and does not assert computational decidability of the tests.

The prefix has cost polynomial in $p$. Through the oscillation and the last wait the cost is $e^{O(p)}$. The retreat, run and sweep together cost at most $C p^2 WF$ for large $p$, with $W=e^{O(p)}$. Scaling by $d$ and dilating time by $V/v$ therefore gives
$$
 T(v)/d\le \frac Vv\,\exp\left(\tfrac23 p\log p+4p\log\log p+O(p)\right).
$$
No Coq or Lean proof of this entire chain is claimed. The control requires neither feedback nor identification of the realized target. Before each hit, the trajectory is the unique solution away from zero range. At a contact the law is used only up to the first zero, which is attained by continuity.
