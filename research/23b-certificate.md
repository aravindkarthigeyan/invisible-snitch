# Round 23B · Verifying the angular inequality

**PROVED with finite integer certificates.** Here are the statement, the reduction to two variables, and the arithmetic specification. See [part A](23a-turn.md) for the meaning of the inequality. The rational decimals below are exact.

## Scalar inequality

Use $0<\beta<\pi$, $q=\cos\beta$, $s=\sin\beta$, $0\le t_0\le1$, $t_0(q+2/7)\le1$. The last condition follows in (23.3) by $D/r_i=2t_0/(1-qt_0)$. Use $m,h,b_0,P_0,M_0,y,F,G,f,g$ from (23.4) and the paragraph above (23.7). Thus $m=1+qt_0$, $h^2=1-(qt_0)^2$, $b_0^2=1-t_0^2$, $P_0=qs$. Let $U^2+Z^2\le1$, $K=(t_0s U+b_0 Z)/h$, $B=hK-P_0$. This is the algebra of (23.5) at parameter 1. There is a bounded function $J(\beta)$ with
$$
\begin{split}
 m(F-G)Z+G(b_0P_0+B)-G'M_0 B-\mathcal P(B)
       +5s^2\left(1-\frac{B}{1-P_0}\right)&\ge J B,\\
 \int_0^\pi J&>.74,\\
 \int_0^\beta J+G(\beta)(\pi-\beta)-.51 F(\beta)&>.74\qquad(q\le.72).
\end{split}\tag{23.9}
$$
Explicitly, write $x=\tan(\beta/2)$ for $q\ge0$ and $x=\cot(\beta/2)$ otherwise, $0\le x\le1$. On $a/256\le x\le(a+1)/256$, $a=0,\ldots,255$, take
$$
 J=s^2 R,\qquad R=\frac{\text{entry }a\text{ or }256+a}{1000}
$$
of the zero-indexed array at the end of [turn23.rs](certificates/turn23.rs), using the second index for $q<0$. Either neighboring value works at a breakpoint. The values need not be positive.

## Eliminating the velocity

Set
$$
 u_1=F'/s=2q f-s^2\,df/dq,\qquad w_1=G'/s=2q g-s^2\,dg/dq,\quad j=1-qt_0,
$$
$$
 H=g-w_1 M_0/s-5/(1-P_0)-R,\qquad c=P_0/h .
$$
We have $|K|\le1$ by $b_0^2+t_0^2s^2=h^2$. Also $|c|\le1$ by $h\ge s$. After subtracting $J B$ and dividing by $s^2$, the expression before the penalty is
$$
 5+g b_0 P_0 + m(f-g) Z + H B .
$$
Use three tests $(a,b,w)$, one per penalty in (23.7). They are
$$
 (H,0,ms^2 f^2/2)
$$
and, for $r=.6,1$, with $l=1.18 u_1$,
$$
 (H+r f s l/2,\quad j l^2/4,\quad m s^2(r f)^2/4).
$$
Indeed the last two squared penalties, after division by $s^2$, are at most
$$
 w-r f s l B/2+b(1+c^2-2cK)
$$
because $B^2\le h^2(1+c^2-2cK)$ and $h^2=mj$. In each test it now suffices to show, with
$$
 L=5+g b_0P_0-aP_0-w-b(1+c^2),\qquad N=a h+2bc,
$$
that $L+N K+m(f-g) Z\ge0$. The coefficient of $U$ in the linear part is $N t_0 s/h$ and that of $Z$ is $N b_0/h+m(f-g)$. The squared norm of these coefficients is
$$
 N^2+m^2(f-g)^2+2N\sqrt{m/j}\,b_0(f-g) .
$$
The verifier tests $L>0$ and $L^2$ at least this expression. Thus the comparison is with every velocity in the disk, with no sampling of controls.

## Exact enclosure

[turn23.rs](certificates/turn23.rs) uses signed fixed-point interval endpoints divided by $D_*=2^{36}$. Addition and subtraction are exact. Multiplication uses all four endpoint products with signed floor and ceiling by shifts, division uses the enclosing reciprocal on a positive interval, and square root uses integer square roots rounded outwards. All shifts on products divided by $2^{36}$ are on signed 128-bit quantities. The products of two signed 64-bit endpoints and the positive left shifts used for a scaled square root fit this type. The code checks narrowing conversions and was compiled with overflow checks enabled.

The boxes are in $x,y\in[0,1]$. The function for coordinates uses monotonicity of $(1-x^2)/(1+x^2)$ and $2x/(1+x^2)$, with the appropriate sign of $q$. The same formulas give $b_0,t_0$ from $y$. In computing $c$, one can use $[-1,0]$ or $[0,1]$ according to sign when the lower bound on $h$ vanishes. This includes boxes reaching the singular limiting corner. The physical comparisons only need $0<\beta<\pi$.

The only transcendental term used is
$$
 \frac{M_0}{s}=\frac2s\arctan\frac{y s}{1-yq}
    =2\int_0^y\frac{du}{1-2uq+u^2}.
$$
It is increasing in $q$ and in $y$, so endpoint evaluation bounds the whole box. The verifier halves the arctangent angle twice using $\tan(\arctan z/2)=z/(1+\sqrt{1+z^2})$. The new squared argument is checked to lie in $[0,1/4)$. The alternating sums through degrees 9 and 10 for $\sum_{k\ge0}(-1)^k w^k/(2k+1)$ bound the arctangent divided by its argument, with $w$ the squared argument. The formula is continuous also at $s=0$ on boxes used in this evaluation.

Begin with one box for each of the 512 entries. Discard a box only if the lower bound on $t_0(q+2/7)$ exceeds 1. A failed enclosure is bisected along a longer side, with a depth check. Passing leaves cover the whole domain. For the last two inequalities in (23.9) divide each entry into 16 subintervals in $x$ and use $|d\beta/dx|=2/(1+x^2)$. To verify a partial integral use the accumulated enclosure plus $[0,1]$ times the signed integral enclosure of the current cell. This is valid because the integrand in $x$ has constant sign there. For the additional positive factor use $\pi-\beta\ge 1.5+q$ for $q\ge0$ and $\pi-\beta\ge s$ for $q\le0$. The first follows from $\pi/2>1.5$ and $\arcsin q\ge q$.

The run checked **99,692** leaves. The full integral was enclosed between $51607326402/D_*$ and $51661699938/D_*$. The lower bound on every required partial expression was $51272869052/D_*$. Both lower bounds exceed $.74$. These are integer comparisons. The tabulated coefficients were chosen with exploratory numerical tests and their provenance plays no role in the proof.

## Two additional applications of round 19

[prices23.py](certificates/prices23.py) uses the same full polynomial verification as [round 19](19-lower.md), with its two other choices of $c$. For $v\ge.99999$ inequality (19.3) holds with
$$
\begin{array}{c|c|c}
 c &g_c(-1)&\text{strict lower bound}\\\hline
 .015&448959483541/68719476736&6.529\\
 .070&984701254265/137438953472&7.160
\end{array}
$$
Each uses all 16,384 pieces. This $g_c$ is unrelated to the cubic and quadratic angular weights. The script also checks $f_1(.6)>1.5$. On each subinterval $[j/200,(j+1)/200]$ it replaces $x$ and $\sqrt{1-x^2}$ in $\sqrt{1-x^2}/(1-x\sqrt{1-x^2})$ by their individual lower bounds, using an integer square root for the latter. This gives a lower sum above $.406$, and the exponential series through degree 5 exceeds $1.5$ there. Finally $\cos(.94)\le1-.94^2/2+.94^4/24<.6$.
