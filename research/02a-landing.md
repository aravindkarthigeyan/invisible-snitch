# Round 2 · Retreat and landing

**PROVED, continued from [part A](02-upper.md).** Retain all its constants and $h=10^{-12}/p$.

## Legs 4 and 5

After the wait put $P=R+P_3(y)$, $s=y^2/n$. The half-angle tangent squared from the new heading is $1/s$. Write $W_0=D^2$ in (2.2), with $U=RF/2$. Thus
$$
 W_0-1+s\log W_0=RF(1+s)/P,\qquad
 P_5=P\frac{W_0+s}{1+s}=RF+P-\frac{Ps}{1+s}\log W_0. \tag{2.4}
$$
The formula extends through $s=0$. The signed half-angle tangent from the reversed axis becomes $y/\sqrt{n W_0}$. The last expression for $P_5$ is the reason no further wait is needed.

Write $D_0=W_0/F$. On the old $h$-tube we have $|s|<.663$ and $|P_3/R|\le 2\cdot10^{-16}/p$. There is a unique holomorphic choice of $D_0$ in $|D_0-(1+s)|<10^{-15}/p$. Indeed in the equation
$$
 D_0-(1+s)=(1+s)(R/P-1)+F^{-1}(1-s(\log F+\log D_0))
$$
use the principal logarithm and Rouché on this circle. The two terms on the right have modulus below $4\cdot10^{-16}/p$ and $10^{-18}/p$, respectively. Here and below $\log F\le100p^2$, since $p+3\le 2.5p$ and $\log(10^{21}p^2)\le49+2p\le40p$. Also $F\ge(10^{21}p^2)^5$. For real $y$, the root is positive and describes the actual motion by strict increase in (2.4). By (2.4) and $|\log D_0|<3$,
$$
 |P_5-RF|\le10R\log F.
$$

Put $U(y)=y/\sqrt{D_0}$ and $J(y)=y/\sqrt{1+s}$. Along the segments of the inverse square root used here the derivative has modulus below 3. Thus $|U-J|\le 5\cdot10^{-15}/p$, so $|U'-J'|\le .01$ on the tube of half width. Since $J'=(1+s)^{-3/2}$, its real part there is greater than $.45$ (on the interval it is at least $(1+1.4^2/3)^{-3/2}$ and $|J''|<30$ on the tube). The function $U$ is odd by symmetry, $U_1=U(Y)\in[.85,1.41]$. Measure half-angle tangents $T$ now **from the negative end**. The addition formula gives
$$
 \sqrt{nF}\,T=K(y)=\frac{U(y)+U_1}{1-U(y)U_1/(nF)}.
$$
On the half tube, $|U|<3$, $|U'|<6$ and direct differentiation gives $|K'-U'|<100/F$, so $\operatorname{Re}K'>.4$. Integrate on line segments in the convex tube. The modulus of the difference of two images is at least $.4$ times the distance, so there is a holomorphic inverse and every disc of radius $.19h$ centered on $K([-Y,Y])$ is in the image (apply the boundary displacement estimate on a slightly smaller disc and the argument principle). Consequently with
$$
 T_m=K(Y)/\sqrt{nF}\in[1,3]/\sqrt{nF},\qquad h_2=10^{-14}/p,
$$
$P_5$ as a function of $T$ is holomorphic on $N_{h_2 T_m}([0,T_m])$ with the same bound. The real survivors range over $0<T<T_m$.

## Leg 6

Take $L=P_5(0)$, the limiting range at the negative end. Normalize lengths and times by $L$. The incoming radius is $b(T)=P_5(T)/L$, and $\chi(T)=1/b(T)-1$ vanishes at zero. The preceding estimate implies
$$
 |b-1|,\ |\chi|\le 30\log F/F,\qquad
 |\chi(T)/T|\le 30\log F/(F h_2 T_m).
$$
The quotient estimate holds outside the disc about zero by division, inside by the maximum principle (or limits of smaller discs). Define
$$
 r=10^{-17}/p^2=10^4/A,\qquad
 m=\frac{\sqrt r}{100\,p\,10^p},\qquad
 \eta=\frac{m r^p}{1000},\qquad \Lambda=(T_m/\sqrt n)^{1/p}.
$$
Then $p\Lambda\le 10^{-10}$, $\Lambda^{-1}\le2A^{5/4}$ and $\Lambda^n\le 9/(n^2 F\Lambda)$. Indeed $1/(n\sqrt F)\le\Lambda^p\le 3/(n\sqrt F)$, $n^{1/p}\le2$ by induction, and $n=2p-1$.

Run at unit speed along $T=0$ for normalized time $p$. For $T>0$ let $\kappa=TE$ and $\lambda=E^{-1/p}$ in (2.1). Then $T=\kappa\lambda^p$. The time equation reads
$$
 1-\lambda+(\kappa^2\lambda-T^2)/n=(1+T^2)(1+\chi(T)).
$$
Setting $\kappa=\sqrt{n(1+\theta)}$ and $\lambda=\Lambda z$ gives the holomorphic equation
$$
 \theta=(n+1)(1+\theta)(\Lambda z)^n+
        (1+T^2)\frac{\chi(T)}{\Lambda z},\qquad
 T/T_m=\sqrt{1+\theta}\,z^p. \tag{2.5}
$$
At $z=0$ use the removable quotient. On $z\in N_{10r}([0,1+10r])$, $|\theta|\le2\eta$, the argument $T/T_m$ lies within $h_2$ of $[0,1]$. For $z$ within $20r$ of $z_0\in[0,1]$, $|z^p-z_0^p|\le20pr(1+20r)^{p-1}<21pr$ and $|\sqrt{1+\theta}-1|\le2\eta$. We have $|z|^n<2$ there. The right side of (2.5) has modulus at most
$$
 4(n+1)\Lambda^n+\frac{120\log F}{F h_2\Lambda}
 \le 10^{20}p^3 A^{-p-7/4}\le\eta .
$$
For the last inequality $\eta=10^{-3}1000^p A^{-p-1/2}/p$ so the ratio is at most $10^{-3.25}p^{3/2}10^{-3p}<1$. Rouché gives one simple root holomorphic in $z$, real for real $z$, with $|\theta|\le\eta$. For real $0\le z\le 1+2\eta$ the continuous $T(z)$ runs from zero to at least $T_m$ since $(1+2\eta)^p\sqrt{1-\eta}>1$. For each $T>0$ in the actual interval this gives $0<\lambda<1$, hence the unique physical solution of (2.1). This argument needs only coverage. It does not assume a global inverse for $z\mapsto T$.

In the frame of the terminal bearing with half-angle tangent $\sqrt n$ at $\theta=0$, the position is obtained by rotating $b\lambda(1-\kappa^2,2\kappa)/(1+T^2)$. In these axes
$$
 \frac{(X,Y)}{2p\Lambda}
 = z\,\frac{b}{1+T^2}\left(
 \frac{(\kappa^2-1)(n-1)+4\sqrt n\,\kappa}{(n+1)^2},\
 \frac{2(\sqrt n\,\kappa+1)(\kappa-\sqrt n)}{(n+1)^2}
 \right).
$$
The parenthesis differs componentwise from $(1,0)$ by at most $3\eta$ by $|\kappa-\sqrt n|\le\sqrt n\,\eta$ and $|\kappa^2-n|\le n\eta$. Also $|b-1|\le\eta$, $|T|^2\le\eta$, by the preceding estimates ($|T|\le 2T_m$). Therefore
$$
 \left|X/(2p\Lambda)-z\right|\le 10\eta,\qquad |Y/(2p\Lambda)|\le10\eta.
$$
Set $\ell=2p\Lambda(1+20\eta)$. The analytic function $X/\ell$ fixes zero and differs from $z$ by at most $40\eta<r/100$ on the tube. For each $x\in N_{2r}([0,1+r])$ Rouché on $|z-x|=r$ supplies a unique solution of $X/\ell=x$ there, simple and varying holomorphically. For real $z\in[0,1+2\eta]$ the derivative is positive by Cauchy, and $0\le X/\ell\le1$ by the upper estimate before rescaling. Thus the survivors after this leg lie on the graph of a function $f_0(x)=Y(z(x))/\ell$ at scale $L\ell$,
$$
 0<x\le1,\qquad f_0(0)=0,\qquad
 |f_0|\le10\eta \quad\text{on } N_{2r}([0,1+r]).
$$
No actual target had bearing zero at the beginning of the approach. All genuine survivors remain separated throughout leg 6 by (2.1).

Continue to [the exact sweep and the deadline](02b-sweep.md).
