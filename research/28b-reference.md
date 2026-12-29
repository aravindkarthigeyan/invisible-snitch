# Round 28B · Applying the uniform estimate to the actual circle

**PROVED.** The following gives a second way to finish the proof of C1. It replaces parts C and D of round 26 by the uniform small-data theorem in [part A](28a-uniform.md) and a coefficient estimate on the incoming reference. In particular, the reference graph **itself** has small transformed data. Constants and speed thresholds in this proof are absolute and not computed. Put
$$
 a_0=p^{.249},\quad b_0=p^{.251},\quad s_0=p a_0,\quad
 S=s_0^{-1/2},\quad D=b_0/a_0.
$$
Follow the construction of [round 26](26-upper.md) until $s=s_0$ in the longitudinal coordinate of [part 26B](26b-reference.md). We use its exact reference inverse hit curve and control, including (26.6)–(26.7).

## 1. The reference slope on complex rays

Write $w$ for a horizontal gap at $s=s_0$. With the notation $h(s)=A s^{-m}$ in part 26B, let $M(w)$ be the slope of the relative vector of the reference point with this gap. It is holomorphic on a neighborhood of the positive half-axis and on the sector $|\arg w|<\pi/2+.1$, and satisfies
$$
 |M^{(j)}(w)|\le C_j S\,s_0^{-j}\quad
       (0\le j\le3,\quad \operatorname{Re}w\ge0). \tag{28.8}
$$
Here the origin is included by the local holomorphic extension. We prove the estimate.

In (26.7) take the terminal time parameter $b=a_0+d$ with $|\arg d|<\pi/2+.3$. Every point $s=s_0+p(1-\xi)d$ of the segment satisfies
$$
 |s|\ge c_1(s_0+p(1-\xi)|d|),\qquad |h^{(j)}(s)|\le C_j S s_0^{-j}
$$
for fixed $j$. The positive-real branch of $s^{-m}$ is analytic on these segments. In fact $s_0^{1/\log p}$ is bounded, and $m>0$ for large $p$. The same bounds hold for $|d|<a_0/2$. Thus (26.7) gives a gap $\widetilde w(\xi)=\xi d R(\xi)$, $R=1+O(pS^2)=1+O(1/a_0)$ and slope $\widetilde M=O(S)$. These are holomorphic in $d$. At $\xi=1$ invert $w=d R(1)$ on $|d-w|=.03|w|$ by Rouché for all nonzero $w$ in the asserted sector. Every root in the larger domain has $d=w(1+O(1/a_0))$, so it is the unique root there and holomorphic on the smaller sector. Near zero use the same argument in the disc about zero, or the nonzero derivative and the inverse function theorem at zero. This gives the bound at order zero. For real $w>0$ the root is positive and unique on that real axis. In particular these are exactly the inverse hit positions, with slopes consistently defined for all positive gaps.

For derivatives away from zero we can now use Cauchy on relative discs. For gaps small compared to $s_0$, first approximate the slope on the segment by
$$
 P(s,w)=h(s)+u(s) w+q(s) w^2,\qquad
 u=\frac{p h'}{p+1},\quad
 q=\frac{u'-V\,B_M(h,h)\,u^2}{1+2/p},
 \qquad B(M,h)=1-\frac{\sqrt{1+h^2}}{\sqrt{1+M^2}} .
$$
The subscript denotes the first derivative. For $|w|\le s_0$, $P=O(S)$, $P_w=O(S/s_0)$ and
$$
 \mathcal E=P_s+(-1/p-V B(P,h))P_w-(P-h)/w
           =O(S |w|^2/s_0^3).
$$
Indeed its constant and linear terms vanish by the two choices. The remaining coefficients have the indicated bound from $|u^{(j)}|\le C S s_0^{-1-j}$, $|q^{(j)}|\le C S s_0^{-2-j}$ for $j=0,1$ and bounded derivatives of $B$. Equivalently use the same bounds for $|w|\le2s_0$ and divide the analytic residual by $w^2$.

For $|d|\le s_0/3$ subtract this polynomial along (26.6) and put $Z=\widetilde M-P(s,\widetilde w)$. The difference equation in $\xi$ is
$$
 Z'=-\left(\frac{p}{\xi R}+p d V\,B[\widetilde M,P;h]P_w\right)Z
       +p d\,\mathcal E(s,\widetilde w),
$$
where the divided difference $B[\widetilde M,P;h]$ in the first argument is $O(S)$ by analyticity. The real part of the parenthesis is at least $p/(2\xi)$ for $0<\xi\le1$. Thus integration from any positive lower endpoint, followed by its decrease to zero using boundedness of $Z$, gives
$$
 |Z(1)|\le C p |d|\frac{S |d|^2}{s_0^3}
              \int_0^1 \xi^{p/2+2}\,d\xi
         \le C S |d|^3/s_0^3 .
$$
In particular $M(w)-P(s_0,w)$ is bounded by $C S |w|^3/s_0^3$ on the sector for $|w|\le s_0/4$. For $\operatorname{Re}w\ge0$ use discs of radius $.02|w|$ and Cauchy on this difference for $|w|<s_0/5$, and on $M$ itself for larger $|w|$. At $w=0$ pass by continuity. This proves (28.8).

## 2. Coefficients and rescaling

Write $f_{\rm ref}(w)=w M(w)$ in Harry's frame at $s=s_0$. The substitution in (28.1) gives, for $w>0$,
$$
 D_0 f_{\rm ref}(w)
     =[z^p]\frac{M(w/(1-z))}{1-z}. \tag{28.9}
$$
Indeed $wD_0 f_{\rm ref}$ is the coefficient of the substituted height. Use $|z|=1-1/p$, where $\operatorname{Re}(w/(1-z))>0$. Cauchy and (28.8) give
$$
 |(D_0 f_{\rm ref})^{(j)}(w)|\le
 \begin{cases}
 C S(1+\log p),&j=0,\\
 C_j S\,a_0^{-j},&1\le j\le3 .
 \end{cases} \tag{28.10}
$$
To check the constants in order, the coefficient prefactor $(1-1/p)^{-p}$ is at most 4. For $-\pi\le\theta\le\pi$, $|1-(1-1/p)e^{i\theta}|\ge c(p^{-1}+|\theta|)$ by the cosine formula. The integral of the negative $(j+1)$st power costs $O(1+\log p)$ for $j=0$ or $O_j(p^j)$ otherwise. The estimate extends to zero by continuity. Scale both positions by $1/b_0$ so the new height is $f_{\rm ref}(b_0 x)/b_0$. Its transform is $D_0 f_{\rm ref}(b_0 x)$ by the definition, with $C^3$ norm on $[0,2]$ bounded by
$$
 C S(1+\log p+D^3)=o(1).
$$

## 3. Exact data and duration

Use [part 26E](26e-joining.md) through step 4, with $n=Jp$. In its real cutoffs take $p+5$ instead of $p+3$ uniform factors, so derivatives through $p+3$ are continuous. On the support the input still has discs of radius $c_4 x$ with size $e^{-2n}$. Hence for $0\le j\le p+3$ the same Cauchy and product calculation gives $e^{-2n}(Cp/x)^j$. Put $w=x-a_0$. On this support $0\le w\le x$ and $x\ge a_0>1$. Differentiating $w^{p-1}\varphi$ to order $p+k$ for $0\le k\le3$ and dividing by $p!$ gives at most
$$
 e^{-2n}(Cp)^{p+k}x^{-1-k}/p!\le C_1^p e^{-2n}
$$
with constants independent of the fixed $J$. After scaling, the extra $b_0^k$ is at most $C_2^p$. Choose a sufficiently large fixed $J$ so this tends to zero. The real extended height is zero at the anchor, and its value over the actual horizontal interval agrees exactly with the transported graph, including its perturbation. The actual labels have $0<w<b_0$ by part 26E.

We may now apply part A directly to the sum of the reference and error after translation and rescaling. All hypotheses of that theorem hold for large $p$, and the time from $s=s_0$ to exact capture is at most **$2pb_0$** in the normalized physical clock of round 26, improving the previous $4pb_0$ for this step. The total remains $\exp(O(p))$, with the earlier waits and the steering scale included as in round 26. Only the real extended height specifies the final sweep. No label has been discarded and no approximate hit is substituted for an exact one.
