# Round 26C · Stability of the gently turning sweep

**PROVED.** Use the reference path of [part B](26b-reference.md), with $s=pa$ and longitudinal and transverse coordinates $(pa,g_0(a))$. In this part put
$$
 a_0=p^{.249},\quad b_0=p^{.251},\quad D=b_0/a_0=p^{.002},
 \quad S=(pa_0)^{-1/2},\quad \mu=p-1 .
$$
Here $D$ without a subscript denotes an aspect ratio. The operator $D_a$ is the differential operator of [round 18A](18a-real.md). All unspecified constants below are absolute and not computed. For sufficiently large $p$, the reference family of points to be hit is a graph at each $a\in[a_0,2b_0]$, of the form
$$
 (x+\mu a,f_0(x,a)),\qquad w=x-a,\qquad
 f_0(x,a)=g_0(a)+wM_0(w,a) .
$$
We extend the reference to arbitrarily late values of $s$ when defining this graph. The real domain we need is
$$
 a\le x\le 4b_0-(a-a_0)/3 . \tag{26.9}
$$

There exists an absolute $C_0$ such that the following holds. At $a_0$ prescribe a real height perturbation $\varphi(x)$ on $[a_0,4b_0]$, of class $C^{p+1}$, vanishing at $a_0$, with
$$
 \|D_{a_0}\varphi\|_\infty+\operatorname{Lip}(D_{a_0}\varphi)\le e^{-C_0p}.
 \tag{26.10}
$$
Starting at the same Harry position at $a_0$ there is a single unit-speed path catching **every** point of the perturbed graph with $a_0\le x\le b_0$ by $a=2b_0$, taking physical time at most $4pb_0$. It is sufficient for the true labels to belong to any subset of these points. The proof gives an iteration specifying the path.

The difficulty is that the reference slope is polynomially small. Inserting it in an exponential upper estimate for the nonlinear operator and then applying Gronwall could cost two exponentials. We estimate the linearization around the reference using a contour on the left and a one-sided spatial weight. The exponential estimates will be used only on terms quadratic in the error.

## 1. The reference graph on a half disk

For fixed $a$, prescribe a provisional contact at $a+d$ with
$\operatorname{Re}d\ge -a_0/2$ and $|d|\le 150 b_0$. On the segment to $a$, the function $h$ in part B has modulus at most $C S$. Indeed the real part of its argument is at least $pa_0/2$, its modulus is at most $152 p b_0$ and the exponent is $-1/2+1/\log p$. Thus (26.7) gives a holomorphic map
$$
 d\longmapsto w=d(1+O(1/a_0)),\qquad |M|\le C S.
$$
All estimates hold on slightly larger open sets by using smaller fixed margins. The absolute error of this map from the identity is $O(D)=o(a_0)$. For each $w$ with $\operatorname{Re} w\ge-a_0/4,\ |w|\le 110 b_0$ use Rouché's theorem on the circle $|d-w|=a_0/10$. The unique root there is simple and holomorphic in $w$. The displacement bound for any root in the larger domain makes the inverses consistent. Substitution gives the stated $M_0$ on this larger half disk, holomorphic with bound $C S$. It is real on the real part and near real $a$ is also analytic in $a$ by the same contraction. For real $w>0$ the hit parameter $d$ is positive since $w/d=1+o(1)$. For $w=0$ the limiting slope is $h(pa)$.

Let $h^0(x,a)=D_a f_0$ and $h^0_*=h^0(a,a)$. The initial superscript here indicates the reference. We have $h^0_*=h(pa)$, $g_0'=p h^0_*$. Use the average operators of round 18A, with $C_p=H$, $M=C_0$, $Q=C_1-C_0$, $c=H(a,a)$ for a general unknown field $H$. Here $H$ denotes a scalar field only. Use
$$
 E=w\partial_x,\quad Q=E M,\quad
 B=1-\frac{\sqrt{1+c^2}}{\sqrt{1+M^2}},\quad U=-\mu B.
$$
The averages applied to $h^0$ give $M_0$ by $D_a(wM_0)=h^0$ and integration from zero gap. Use subscripts 0 for the corresponding $Q_0,B_0,U_0$. On the real domain and on the needed smaller complex half disk $|M_0|\le CS$, $|B_0|\le C S^2$. In particular $|U_0|\le C/a_0$.

The graph is swept by the reference path. Indeed the real trajectories of the backward construction remain on their respective fixed-hit-parameter curves as $a$ changes, by restriction of (26.7). Therefore $x'=U_0$ in the clock $a$ and
$$
 (f_0)_a=\mu(M_0+B_0Q_0),\qquad
 (h^0)_a=\mu D_a(B_0Q_0). \tag{26.11}
$$
The first equality follows using $(f_0)_x=M_0+Q_0$ and the target's transverse derivative $\mu(1-B_0)M_0$. For the second, differentiate $D_a f_0=\partial_x^p(w^{p-1}f_0)/p!$ in $a$ at fixed $x$. The term from $\partial_a w^{p-1}$ cancels $\mu D_a M_0$, since $w^{p-2}g_0$ is killed by $p$ derivatives. The formulas extend to the boundary by continuity.

## 2. Equation for the error

Write $H=h^0+l$, put $M_l=C_0(l)$ and $Q_l=E M_l$, and use a star for the field on the diagonal. The desired equation $H_a=\mu D_a(BQ)$ reduces exactly to
$$
 l_a+U l_x=\mathcal R(l),\qquad
 \mathcal R(l)=\mu\{D_a(BQ-B_0 Q_0)-B l_x\}. \tag{26.12}
$$
There is no derivative of $l$ needed on the right, as seen below. This subtraction cancels the transport error involving $(h^0)_x$ as well. For the linearization at zero use the primitive
$$
 F(M,c)=M-\sqrt{1+c^2}\operatorname{arsinh}M,\qquad BQ=E F.
$$
Since $D_a E=(1+E)D_a$, the linear term divided by $\mu$ is
$$
 \mathcal L l=(1+E)D_a(B_0 M_l)-B_0 l_x+
                   (1+E)D_a(F_c(M_0,h^0_*))\,l_* . \tag{26.13}
$$
This identity is initially for smooth inputs, then for spatially Lipschitz inputs a.e. by the average derivative rules. Below we give its continuous form.

On each slice write
$$
 \sigma=p/(20b_0),\qquad
 N_a(l)=\max\{\sup e^{-\sigma x}|l|,
           (a_0/p)\operatorname*{ess\,sup} e^{-\sigma x}|l_x|\}.
$$
We use this norm only for Lipschitz functions. It controls pointwise values and increments by integration. We will prove
$$
 N_a(\mathcal L l)\le C pD^3 S^2\, N_a(l)/a_0. \tag{26.14}
$$

## 3. A contour estimate for the linearization

Write $b(w)=B_0(w)/w$, removable at zero, and $f(w)=F_c(M_0(w),h^0_*)$. We suppress $a$ and write $l(w)$ locally for $l(a+w,a)$. On the half disk of step 1 with a fixed loss of margin we have $|b|\le C S^2/a_0$ and $|f|\le C S^2$. Use the disk about zero of radius $a_0/5$ for the first estimate there, by division and the maximum principle. At real $0\le w\le4 b_0$ Cauchy estimates give $|b^{(j)}|\le C S^2/a_0^{1+j}$ for $j\le2$.

The averaging identity $w^p M_l=p\int_0^w(w-u)^{p-1}l(u)\,du$ and the product rule give
$$
 D_a(B_0 M_l)=b(w)l(w)+\int_0^w K(w,u)l(u)\,du ,
$$
$$
 K(w,u)=\sum_{j=1}^p\binom pj b^{(j)}(w)\frac{(w-u)^{j-1}}{(j-1)!}
   =\frac{p}{2\pi\mathrm i}\oint
     \frac{b(\zeta)}{(\zeta-w)^2}
       \left(\frac{\zeta-u}{\zeta-w}\right)^{p-1}\,d\zeta . \tag{26.15}
$$
The last equality is the binomial theorem after applying Cauchy's formula for each derivative. The contour is the positively oriented boundary of $|\zeta|\le100 b_0,\ \operatorname{Re}\zeta\ge-a_0/8$. For $0\le u\le w$ the ratio in (26.15) has modulus at most 1 on the line and at most $1+(w-u)/(96b_0)$ on the arc. Its powers up to $p$ are bounded by $e^{\sigma(w-u)/2}$. The same reasoning applies to
$$
 D_a f=\frac1{2\pi\mathrm i}\oint
   \frac{f(\zeta)}{(\zeta-w)^2}
   \left(\frac{\zeta}{\zeta-w}\right)^{p-1}d\zeta .
$$
The contour length is $O(b_0)$ and $|\zeta-w|,|\zeta-u|\ge a_0/8$. Differentiation on the contour therefore gives, for total derivative orders $j\le2$ in $w,u$,
$$
 |\partial^j K|\le C p^{1+j} D S^2 a_0^{-2-j} e^{\sigma(w-u)/2},\qquad
 |(D_a f)^{(j)}|\le C p^j D S^2 a_0^{-1-j} e^{\sigma w/2}.
$$
In particular the linearization has the following continuous form:
$$
\begin{split}
 \mathcal L l={}&(b+w b')l(w)+wK(w,w)l(w)\\
 &+\int_0^w (K+wK_w)l(u)\,du+(1+E)D_a f\ l(0).
\end{split} \tag{26.16}
$$
Indeed $w b l_x$ cancels exactly. After applying the weight to the integral the remaining exponential integrates to at most $2/\sigma=40 b_0/p$. For the value norm, the two local terms cost at most $C(1+D+pD^2)S^2/a_0$, the integral at most $C(D^2+pD^3)S^2/a_0$, and the diagonal term at most $C(D+pD^2)S^2/a_0$, all times $N_a(l)$. For the derivative norm, the scale $a_0/p$ pays each further kernel derivative, including either derivative of $K(w,w)$, and a derivative of $l$ in the local terms. The new integral endpoint term costs at most $C(D+pD^2)S^2/a_0$ after the scale factor. These estimates prove (26.14). In particular a bound on the derivatives of the coefficients term by term before summation in (26.15) is unnecessary.

Continue to [the nonlinear estimates and reconstruction](26d-nonlinear.md).
