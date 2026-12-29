# Round 26D · The nonlinear estimates and exact reconstruction

**PROVED, continued from [part C](26c-stability.md).** We finish the stability theorem there. Constants denoted by $C$ may increase by absolute factors, with no numerical values claimed. In particular a fixed power of $p$ or of $b_0$ can be absorbed in $C^p$.

## 4. The remainder is quadratic in a small Lipschitz error

Continue to write $H=h^0+l$ and let $\delta=\|l\|_\infty+\operatorname{Lip}_x l$ on a given slice. For $\delta\le1/100$ write
$$
 b_1=B-B_0,\qquad b_2=B-B_0-B_M^0 M_l-B_c^0 l_*,
$$
where derivatives with superscript zero are taken at the reference. Then
$$
 \mathcal R(l)/\mu-\mathcal L l
    =D_a(b_1 Q_l)-b_1 l_x+D_a(b_2 Q_0). \tag{26.17}
$$
We claim the right side has a derivative-free continuous expression in the values of $l_*,C_0(l),\ldots,C_p(l)$, with sup plus spatial Lipschitz norm bounded by $C^p\delta^2$. Its dependence on $l$ is Lipschitz for the sup norm on slices with the indicated bound, with a finite constant depending on $p$.

Here are the jet bounds used to prove the claim. As in [round 18A](18a-real.md), let $P(X)=X(X+1)\cdots(X+p-1)$, so $wD_a=P(E)/p!$. For $i\le p$,
$$
 |E^i M_l|,\quad |\partial_w E^i M_l|\le 2^i i!\delta .
$$
The derivative bound is a.e. and the values are Lipschitz up to the boundary. Indeed $E C_j=(j+1)(C_{j+1}-C_j)$ for $j<p$, and spatial Lipschitz constants of the averages do not exceed that of $l$. After $i$ operations the sum of absolute coefficients is at most $2^i i!$. At $i>0$, $E^i M_l$ vanishes at zero, since all averages agree there. Thus its value has the extra factor $\min(w,1)$ there and throughout the domain by the two bounds. The same rules with bound $C^{i+1}i!\delta$ and a factor $\min(w,1)$ for the values hold for $E^i Q_l$, $0\le i<p$. In particular no non-averaged derivative is needed among these values.

For $M_0$, use the complex variable $\xi$ of the germ $M_0(e^\xi w,a)$ at zero. The argument stays on the larger half disk of part C for $|\xi|\le 1/10$ and $0\le w\le4 b_0$. Its ordinary $w$ derivative there is $O(S/a_0)$ by the spare complex margin. Thus the same bounds hold with $C^{i+1}i!$ in place of $2^ii!\delta$ for all orders $i$ and also for $Q_0=E M_0$. A positive Euler derivative of $M_0$ and every Euler derivative of $Q_0$ again vanish at zero.

For $k=1,2$ and $0\le i\le p$ these estimates imply
$$
 |E^i b_k|\le C^{i+1} i!\delta^k\min(w,1),\qquad
 |\partial_w E^i b_k|\le C^{i+1} i!\delta^k.
$$
In detail, in the germ with variable $\xi$ replace the increment $M_l$ by its degree-$p$ Taylor polynomial in that variable using $E^i M_l/i!$. On $|\xi|\le1/10$ this polynomial and its ordinary $w$ derivative have bound $2\delta$. Use the analytic function $1-\sqrt{1+c^2}/\sqrt{1+M^2}$ there with the reference variables and increments $(M_l,l_*)$. Taylor's formula in those increments, through degree $k-1$, bounds the remainder and its $w$ derivative by $C\delta^k$. The arguments have a fixed positive distance from the singularities. By Cauchy the coefficients give the displayed derivative bounds, since the finite polynomial has the correct jets through degree $p$. At $w=0$ the reference inputs coincide and so do the two increments, identically in the truncated jet. Both remainders vanish there, giving the factor for the values. These statements concern only spatial derivatives on a fixed slice.

Multiplication by $w$ removes the derivative of $l$ from (26.17). Indeed the resulting expression is
$$
 \frac{[P(E),b_1]Q_l}{p!}
    -p b_1(l-C_{p-1}(l)) +\frac{P(E)(b_2 Q_0)}{p!}. \tag{26.18}
$$
We used $D_a Q_l=l_x-p(l-C_{p-1}(l))/w$. In the commutator at least one derivative falls on $b_1$, leaving at most $p-1$ on $Q_l$. All powers of $E$ required in (26.18) are therefore covered by the estimates. In each product **both** factors vanish at least linearly at the diagonal, including $l-C_{p-1}(l)$. The product rule at order $i$ costs at most $C^{i+1}i!$ since $\binom ij j!(i-j)!=i!$. If $p_i$ are the nonnegative coefficients of $P$, their weighted sum divided by $p!$ costs at most $C P(Cp)/p!\le C_1^p$ for another absolute constant. We obtain bounds
$$
 C_1^p\delta^2\min(w,1)^2,\qquad
 C_1^p\delta^2\min(w,1)
$$
for (26.18) and its first spatial derivative. Division by $w$ proves the claim, with continuous value zero at the diagonal. For the asserted sup Lipschitz dependence with fixed $p$, each undifferentiated factor varies by at most $C_p\|l-\tilde l\|_\infty$ by the average expressions and ordinary smoothness of the coefficients on bounded sets. The other factor still gives the required $\min(w,1)$. This shows why the division does not demand a sup bound on the difference of the spatial derivatives.

## 5. A solution by characteristics

In the norm of part C the preceding paragraph, including the factor $\mu$, costs at most $C^p N_a(l)^2$ since $\sigma x\le p/5$ on (26.9). Also
$$
 \|U\|_\infty\le C/a_0,\qquad \operatorname{Lip}_x U\le C/a_0^2
$$
whenever $N_a(l)\le e^{-C_2p}$ with $C_2$ sufficiently large. Indeed the reference bounds follow from $B_0=O(S^2)$ and the spatial Cauchy estimate on disks of radius comparable to $a_0$; the exponentially small error in the averages and their first derivatives contributes less than either bound. Use (26.14), increasing $C_2$ to absorb the nonlinear term. On this ball
$$
 N_a(\mathcal R(l))\le K_p N_a(l),\qquad K_p=C pD^3/a_0^2.
$$
Here $\mu p S^2/a_0\le p/a_0^2$. Crucially
$$
 K_p b_0=O(pD^4/a_0)=o(p),\qquad
 (\sigma C/a_0+C/a_0^2)b_0=o(p). \tag{26.19}
$$

Let $i=D_{a_0}\varphi$. Start with $l^0=0$. For successive $l^j$ solve
$$
 l^{j+1}_a+U(h^0+l^j)\partial_x l^{j+1}=\mathcal R(l^j),
 \qquad l^{j+1}(x,a_0)=i(x)
$$
by evaluation of $i$ at the initial point of the backward characteristic and addition of the integral of the right side. All backward paths stay in (26.9), since $|U|<1/4$ and the two edge slopes are 1 and $-1/3$. The coefficients are continuous in time and Lipschitz in space. Writing $\kappa=\sigma C/a_0+C/a_0^2$ with a sufficiently large constant, this gives
$$
 N_a(l^{j+1})\le e^{\kappa(a-a_0)}N_{a_0}(i)
 +K_p\int_{a_0}^a e^{\kappa(a-t)}N_t(l^j)dt.
$$
For the value bound use the characteristic displacement at most $C(a-t)/a_0$ in the weight. For the derivative bound compare two characteristics whose separation is at most their terminal separation times $e^{C(a-t)/a_0^2}$. Integrate the weighted Lipschitz estimate between their positions, divide by the terminal separation and let it tend to zero. One can use any continuous upper majorant for the slice norms in this argument.

With (26.10), induction bounds all the norms by $e^{-C_0p}\exp((\kappa+K_p)(a-a_0))$. Choose $C_0>C_2+2$. By (26.19) the ball condition, and hence also the smallness condition on $\delta$, holds for all iterates for sufficiently large $p$. For fixed $p$ all the coefficients are Lipschitz in the input for the sup norm on slices by (26.16), (26.18) and the averages. Comparison of two successive characteristic formulas therefore bounds their sup difference by $C_p$ times the integral of the preceding sup difference. The change in the backward path uses the spatial Lipschitz constant of $U$ and the change in the integrand uses that of the source, both finite. Iterating gives the exponential series bound for uniform convergence. The limit is spatially Lipschitz and jointly continuous. It satisfies the characteristic formula with its own coefficients. Comparison along a characteristic and then on one space slice gives joint Lipschitz regularity, hence (26.12) a.e. One can compare two points using a backward characteristic from the later one, as both endpoints on the earlier slice are in the domain.

## 6. Reconstruction at exact contact

Use the averages of $H=h^0+l$ and set
$$
 g(a)=g_0(a_0)+p\int_{a_0}^a H(t,t)\,dt,\qquad f=g+wM .
$$
The average identity gives $f_x=M+Q$. At $a_0$ the perturbation is exactly $\varphi$ since $D_{a_0}(w M_l)=i$ and $\varphi(a_0)=0$. More explicitly the difference after multiplication by $w^{p-1}$ has $p$-th derivative zero and vanishes to order $p$. By (26.11) and (26.12), $H_a=\mu D_a(BQ)$ a.e. Integrate in
$$
 w^p M=p\int_a^x(x-t)^{p-1}H(t,a)\,dt
$$
to recover $f_a=\mu(M+BQ)$ by the calculation of [round 18A](18a-real.md). To check the regularity conditions there, $H$ is Lipschitz for each fixed $p$, since the reference is smooth on the compact domain. The Euler identities for the averages make $E^j(BQ)$ Lipschitz for $j<p$ and $O_p(w^2)$ at zero: each term contains two vanishing factors. The $p$-th Euler derivative exists a.e. and is locally bounded up to zero, since one extra derivative of a Lipschitz function suffices in the last term. The first $p-1$ derivatives of $w^{p-1}BQ$ vanish at zero including order zero, and its $p$-th derivative is bounded a.e. by the commutator formula with $H_x$ as in round 18A. This justifies the repeated integration, initially for a.e. point. The right side of the resulting $f_a$ equation is continuous. Integrating for a.e. fixed $x$ and passing to all $x$ yields the ordinary derivative in the interior. Thus there is no assumption about evaluating a plane a.e. identity on a specific target.

Finally move Harry along $(pa,g(a))$ with $dt/da=p\sqrt{1+H(a,a)^2}$. This is a unit-speed path. With $x'=U$ the target $(x+\mu a,f(x,a))$ has relative vector $w(1,M)$ and derivative $\mu(1-B)(1,M)$ in the $a$ clock until $w=0$. This is exactly the prescribed motion. For $x(a_0)\le b_0$, the right bound of (26.9) cannot be reached before $a=2b_0$, by $|U|<1/4$. The gap has derivative at most $-3/4$, so it hits zero by then, with continuous first contact and positive gap until that time. A point at zero initial gap is already caught. The diagonal value $H(a,a)=h(pa)+l(a,a)$ has modulus below 1, hence the physical time bound $4pb_0$. This proves the stability result.
