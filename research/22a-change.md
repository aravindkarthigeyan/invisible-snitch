# Round 22A · Physical realization of a change of angular coordinate

**PROVED.** Write $p=\lceil1/(1-v)\rceil,\ V=1-1/p,\ L=\log p$. All asymptotic assertions are for large $p$ and all implicit constants and thresholds are absolute and not computed. The construction here replaces the third operation of round 12. The aim is to implement, after orienting and scaling the angle at one end,
$$
 t\mapsto G(t)=\tfrac14(t-1/(Lt)),\qquad 1/L\le t\le 4+1/L.
 \tag{22.2}
$$
The term $1/(Lt)$ increases the derivative at the left end without reducing the derivative at the right. This is a real change effected by motions of Harry. We do not simply assign a new coordinate and assume it to be a physical angle.

## Two more choices of the spiral parameters

Recall (20.2) with $K=1+\omega^2$, $r_\pm=(1\pm d_*)/K$. We need the estimate (20.4) for **fixed** examples with $\gamma=\sqrt2$ and $\gamma=1$. For the argument the only required eigenvalue inequalities in [part 20A](20a-spiral.md) are positivity of the escape rate, negativity of the other saddle rate, and $0<b<\delta<b_2$ at the sink, with $b<1$. The same wedge and nonzero projection then suffice. Here $\delta$ is the scale in $y=r'/(\delta D_*)$. The characteristic polynomial in the logarithmic clock at radius $r$ is
$$
 X^2+(2-1/r)X+K-1/r .
$$
For example the Jacobian in $(r,\theta)$ has diagonal $(-1,1/r-1)$ and off-diagonal entries $\omega r,-\omega/r$ by (20.2).

First use $\omega=1-\delta,\ d_*=\beta\delta^2$ with $1/8\le\beta\le3/8$. The expansion (20.3) has $2\beta$ in place of $3/4$, with its factored error uniform on this compact interval. The same strict wedge inequalities follow. The rescaled rates give
$$
 \gamma\longrightarrow \frac{1-\sqrt{1-2\beta}}{\sqrt{1+2\beta}-1}
   =\frac{1+\sqrt{1+2\beta}}{1+\sqrt{1-2\beta}}.
$$
The endpoint limits straddle $\sqrt2$. Take $\delta$ fixed small and then use continuity in $\beta$ to attain this exact value.

For the second choice fix $d_*>0$ small and let $1/2\le\omega\le3/4$, taking $\delta=1/8$ in the wedge coordinates independently of $\omega$. The small signed eigenvalue at $r_-$ is
$$
 a(d_*)=\frac{K d_*}{1-\omega^2}
    +\frac{K(1-3\omega^2)d_*^2}{(1-\omega^2)^3}+O(d_*^3).
$$
Substitute the Taylor expansion in the characteristic polynomial, using the simple zero at $d_*=0$ and the nonzero other root $-(1-\omega^2)$. This also proves uniformity. The slow sink rate is $b=-a(-d_*)$. Thus $b/a$ straddles 1 at the two endpoints and equals 1 at an intermediate choice. Uniformly, $0<b<\delta<b_2$ and $r_+<1$ for small $d_*$. The wedge still works. Its equation is $x_s=y$,
$$
 y_s=O(d_*)x(1-x)+\left((\omega^2-1)/\delta+O(d_*)\right)y
$$
on the wedge, with strictly positive first term at $0<x<1$, by the exact formula for $J(r,0)$, Taylor expansion in $r'$ and the bounded derivatives in this chart. The coefficient of $y$ is at most $-3.5+O(d_*)$. Both strict boundary signs follow.

In either choice the positive $\sigma$ chart is valid uniformly since the limiting $U\sin\theta$ is bounded away from zero. For a selection rule use the first sufficiently small dyadic parameter in decreasing order starting at $2^{-4}$ with the stated strict inequalities on the compact parameter interval (at the open wedge edge use the factored inequality after division by $1-x$), the endpoint ratios strictly straddling the desired value, and the least parameter giving equality. Existence was just proved. The constants $k_0$ of (20.4) are those of the selected spirals.

## A power on polynomially varying inputs

Suppose the incoming tangent, with an appropriate choice of reference, is $w/p$, where $w$ is real positive on the interval. On the complex discs used below suppose $L^{-C}\le |w|\le L^C$ with $|\arg w|\le1/2$. Suppose the physical radius function on these discs has bound $B\ge1$. Put $D_j=Bp^5$ and wait $r_-D_j/V$. As in [part 20B](20b-iteration.md) this puts the normalized radius for the spiral with starting scale $D_j$ within $p^{-5}$ of $r_-$. Use the input $W=L-\log w$ in (20.4), with the branch real on the interval. The error in radius is less than $e^{-2\operatorname{Re}W}$ for large $p$ and $\operatorname{Re}W=L+O(\log L)$. Run for logarithmic duration
$$
 T=\frac{(1+\gamma)L-\log A-k_0}{b},
$$
where $A$ is 1 or $L$. This meets the real-time condition in (20.4) with $d_0=1/4$. In the outgoing sign convention the new normalized tangent, meaning $p$ times the true tangent, is
$$
 A\,w^{-\gamma}(1+O(p^{-c})),\qquad c>0 .
$$
The radius remains holomorphic with bound $3D_j e^T$. Thus costs and bounds increase by polynomial factors in $p$. The same statement holds on each local disc independently, with uniform constants. A polynomial in $L$ times a negative power of $p$ is smaller than every fixed negative power of $L$.

For an incoming signed tangent $y/p$ with $y$ in an interval of $[-2,2]$ whose right end is $c_3$, set $t=c_3-y+1/L$. Work on any disc centered at a real $t_0$ in the interval with radius at most $t_0/1000$, on which the incoming radius has a polynomial bound. Reorient by tangent $(c_3+1/L)/p$ and take decreasing angles, giving normalized tangent $t/(1+(c_3+1/L)y/p^2)$. Use two of the $\gamma=\sqrt2$ spirals, first with $A=1$, then with $A=L$. The normalized tangent is now $Lt^2+O(p^{-c})$ for a possibly smaller $c>0$. Shift the zero by a tangent $-1/p$, giving $1+Lt^2+O(p^{-c})$ by the addition formula. Use the $\gamma=1$ spiral, $A=1$. Its normalized tangent is
$$
 \frac{1}{1+Lt^2}+O(p^{-c}).
$$
All logarithms in these steps are on the branch near positive values because the input arguments start within $.002$ of zero, multiplication by $\sqrt2$ occurs twice, and the addition of 1 preserves the right-hand sector. Real errors remain much smaller than the real arguments. Finally reorient by $1/(2p)$ with decreasing sign. The new angle is
$$
 \theta=(X+O(p^{-c}))/p,\qquad X=\frac{Lt^2-1}{Lt^2+1}.
$$
In these formulas arbitrary fixed powers of $L$ are absorbed by decreasing $c$ finitely many times. For every complex input on the stated discs,
$$
 |X|\le1-c_1/L . \tag{22.3}
$$
Indeed $1-|X|^2=4\operatorname{Re}(Lt^2)/|1+Lt^2|^2$ and $|Lt^2|$ is between fixed positive multiples of $1/L$ and $L$.

## A cubic angular flow

We next implement
$$
 X\mapsto X/\sqrt{1-X^2}.
$$
This stage is an approximation of an angular flow. The next arc estimates use the exact path including its error. There will be no approximate identification of hits.

Choose $\sigma=L^{-80},\ n=\lceil L^{900}\rceil,\ \eta=1/(\sigma\sqrt n)$, so $\eta^2\sigma^2=1/n$. Initially increase the angle to $\sigma(X+O(\sigma^2))$. To do so wait for $W/V$ with $W=B p^{10}$ for the current bound $B$, then aim at the zero direction at speed $V$ for $W\log(p\sigma)/V$. By (10.1) with this logarithmic magnification and angle $\theta$, the outgoing tangent $q$ satisfies
$$
 q e^{q^2/2}=p\sigma\,\tan(\theta/2)
 \exp\left(\tan^2(\theta/2)/2+\log(p\sigma)
       ((1+\tan^2(\theta/2))/(1+g)-1)\right),
 \qquad |g|\le p^{-10}.
$$
The inverse near zero is holomorphic with linear term 1 and cubic error. Taking twice the arctangent proves the assertion. The range in units of $W$ is bounded by 2 by (2.2).

At each of the following $n$ steps use three short speed-$V$ motions, each with its **own** new wait $W/V$, $W=Bp^{10}$, $B$ the current radius bound. For each such motion increase the bound to $2W$ afterwards. In fixed axes the headings are $\pi/2,-\pi/2,0$ and the durations are $W\eta/V,W\eta/V,W\eta^2/V$, respectively, using the current $W$. Their short-time angular equations from radius 1 in units of the respective wait are those of (14.2). Thus at the start of any step with $|\theta|<.1$ the map is
$$
 \theta\longmapsto \theta+\eta^2\sin\theta(1-\cos\theta)
       +O(\eta^3+p^{-10}).
$$
In detail, the pair about the perpendicular axis gives $\sin(\theta-\pi/2)\cos(\theta-\pi/2)=-\sin\theta\cos\theta$ in the quadratic term. The last motion adds $\sin\theta$. Errors in each reset radius are bounded by $p^{-10}$, so uniform analytic short-time dependence proves the estimate with bounded outgoing radii also on the complex discs. No assumption of exact resetting has been used.

Write $x_j=\theta_j/\sigma$. Uniformly while $|x_j|\le C\sqrt L$ we obtain
$$
 x_{j+1}=x_j+n^{-1}(x_j^3/2+E_j),\qquad
 |E_j|\le C'(\sigma^2 L^{5/2}+\eta/\sigma^3+n p^{-10}/\sigma).
$$
Here $\eta/\sigma^3=1/(\sigma^4\sqrt n)$. With the stated $n$ this is at most $L^{-130}$. Thus $|E_j|\le C''L^{-125}$ and the initial difference is $O(L^{-160})$. The constants may depend on the fixed constant in (22.3).

Compare with $\xi(s)=X(1-sX^2)^{-1/2}$ for $0\le s\le1$, solving $\xi'=\xi^3/2$ with the branch positive for real inputs. By (22.3), $|\xi(s)|^2\le (1-s+c_2/L)^{-1}$ for a fixed $c_2>0$, using $|\xi|^2\le (|X|^{-2}-s)^{-1}$ if $X\ne0$. Its second derivative is $3\xi^5/4$. While the difference from this solution at mesh points is at most $L^{-10}$, the cubic Lipschitz constant between the two arguments is at most $4/(1-s+c_2/L)$ for sufficiently large $L$. Thus the accumulated multiplicative error factor is at most
$$
 \prod_{j=0}^{n-1}\left(1+\frac{4/n}{1-j/n+c_2/L}\right)
 \le\exp\int_0^1\frac4{1-s+c_2/L}\,ds\le C L^4 .
$$
The sum of the local Taylor discretization errors is $O(L^{5/2}/n)$. Together with the initial and step errors this proves $x_n=\xi(1)+O(L^{-100})$ and closes the bootstrap. In particular the angles remain in the stated domain and the holomorphic estimates hold throughout.

On the real interval and by analytic continuation on each disc,
$$
 \xi(1)=\frac{Lt^2-1}{2\sqrt L\,t}=\frac{\sqrt L}{2}(t-1/(Lt)).
$$
Hence the new tangent is $r=\sigma\sqrt L\,G(t)+O(\sigma L^{-100}+\sigma^3 L^{3/2})$. Take one last reset by $W=Bp^{10}$ and use the long retreat (10.3) with $F_*=(p\sigma\sqrt L)^2$, running at speed $V$ for $WF_* /(2V)$ opposite to the angle zero. Its $D$ is $1+O(\sigma^2 L+p^{-10}+\log F_*/F_*)$ by the formula or contraction near 1. Thus $p$ times the actual outgoing tangent is
$$
 \widetilde G(t)=r/(\sigma\sqrt L\sqrt D)=G(t)+O(L^{-90}). \tag{22.4}
$$
The new radius is bounded by $2W F_*$ on the input discs. The cost and range through the whole stage are bounded by $\exp(O(L^{901}))=\exp(o(p))$ starting with a fixed polynomial bound. All individual waits and orientations are fixed from the initial data. Every leg here has speed at most the target speed. The complete argument and new bound are in [round 22](22-upper.md).
