# Round 13B · Uniform integrated stretching for arbitrary steering

**PROVED.** Let $P=1/(1-v)$, $0<m\le1$, $R\ge m$, $M=R/m$ and define
$$
 j(M)=\lceil256M\rceil+1,\qquad k(M)=16\cdot 2^{j(M)}.
$$
For **any** prescribed path, at **any** time $0\le t\le (1-m)dP$, the entire length of the front inside the closed disk of radius $Rd$ about Harry is at most
$$
 \boxed{\quad 64\pi\, d\,\frac{R^2}{m}\,(2j(M)+1) k(M).\quad} \tag{13.3}
$$
The constants are intentionally loose. In particular for fixed $m,R$ this bound does not grow with $P$. It measures the sum of lengths over all portions in the disk, without any graph or bound on their number assumed. By smoothness in the starting label this is the integral of the pointwise stretching factor with respect to initial arclength over those labels.

## PROVED · A quantitative obstruction to too many intersections

Use $d=1$ and then divide space and time by $m$. The initial radius is $A=1/m\ge1$. Until the observation time $t/m$, all true ranges are at least 1 by closing, and the maximum possible range drop over the entire interval is $A-1$. This argument also works for any earlier end time. Consider an oriented line at distance at most $1/4$ from Harry at the end of such an interval. Use signed distance $q$ along the line from its closest point. Denote the initial relative position traced back from that line by $B(q)$ whenever it exists without a zero. Write
$$
 F(q)=\frac{B(q)\cdot B(q)-A^2}{4A},\qquad h=1/256 .
$$
For complex arguments the dot is bilinear. At a point of the front $F=0$. More generally at a real center where the backwards trajectory exists and $|F|\le1/16$, we have
$$
 \big||B|-A\big|\le4|F|\le1/4 .
$$
By closing the range throughout this history is at least $3/4$. The complex contraction calculation of [round 5](05-lower.md) extends $B$ holomorphically to radius $4h$ and a little beyond, with increments of norm at most the argument increment. On the $4h$ disk, $|F|\le1$ since
$$
 |F(z)-F(q)|\le 4h(2A+1/2+4h)/(4A).
$$
These statements apply as well if the exact initial front consists of only some labels on the initial circle. The auxiliary histories used here need not be among those labels.

**Propagation test.** Suppose $|q_0|\le M$, the $4h$ disk has the properties just stated, and
$$
 \sup_{|z-q_0|\le h}|F(z)|\ \le\ \exp(-4\cdot2^{j(M)}).
$$
Step from $q_0$ toward 0 in at most $j(M)$ steps of size at most $h$. At each center the bound on the disk of radius $2h$ is the square root of the preceding bound on radius $h$, by the three-circles calculation in [round 5](05a-straight.md). The next center and its $h$ disk are covered. At the new center the bound is still $\le e^{-4}<1/16$. The real trajectory already exists by the complex contraction on the previous disk, so the new $4h$ disk is available with bound 1. Real uniqueness identifies the continuations. The last center would have range at least $3/4$ at the end, whereas at $q=0$ the range is at most $1/4$. This is impossible.

In any interval of length $h$ contained in $[-M,M]$ there are fewer than $k=k(M)$ distinct intersections. Otherwise center a disk at one intersection and use $k$ distinct zeros $q_i$ within $h$. Divide $F$ by $\prod_i (z-q_i)$, filling removable singularities. On the circle of radius $4h$ the quotient is bounded by $(3h)^{-k}$, hence also inside. On the $h$ disk we obtain
$$
 |F|\le (2/3)^k\le e^{-4\cdot2^{j(M)}}.
$$
This violates the propagation test. Partitioning into intervals gives the bound $(2j(M)+1)k(M)$ on the number of intersections inside radius $M$ with **each** of the indicated lines. No estimate based on the multiplicity of a tangent zero is needed.

## PROVED · From crossings to length

In the scaled units let $\gamma(\alpha)$ be the relative front at the observation time with the initial angle as parameter. It is a regular simple closed curve. Indeed, smooth dependence in initial positions applies before contact, pairwise noncontraction gives injectivity on the circle, and passage to the derivative gives $|\gamma'|\ge A$. This applies to a merely Lipschitz $H$ by using absolute target positions in the ODE, whose field is continuous in time and smooth in the state away from contact.

Let $n(\phi)=(\cos\phi,\sin\phi)$. For any fixed $\phi$, write $g=n(\phi)\cdot\gamma$. Then
$$
 \int_{\{|\gamma|\le M,\,|g|\le1/4\}} |g'(\alpha)|\,d\alpha
 \le \tfrac12(2j(M)+1)k(M).
$$
Indeed split the open set where $g'\ne0$ into its countably many intervals of constant sign, use the scalar substitution formula on each, and sum the multiplicities. The part with $g'=0$ contributes zero. The repeated starting point in the closed parameter interval is immaterial.

For a fixed point with $1\le|\gamma|\le M$, normals within angle $\eta=1/(4M)$ of the perpendicular to $\gamma$ satisfy $|g|\le1/4$. The integral of $|\gamma'\cdot n|$ over this window is at least $(\eta^2/4)|\gamma'|$. To check, if the component of the unit tangent along the window center has absolute value $\ge1/2$, add the projections at opposite offsets by the triangle inequality and integrate to get at least $\sin\eta$. Otherwise the component in the perpendicular direction has absolute value at least $1/2$, so subtract the projections and obtain at least $1-\cos\eta\ge\eta^2/4$. Integrating first in $\phi$ and reversing the order proves the scaled bound $64\pi M^2(2j(M)+1)k(M)$. Multiplication by $md$ yields (13.3).

**Scope check.** The bound does not control the length of the whole front if $R$ must grow with $P$, nor is it uniform as $m\downarrow0$. It does cover the following question. Fix $0<a<1$ and $C\ge1$. Consider all initial labels that come within $ad$ of Harry **at any time** by $CdP$. At the earliest possible such time $(1-a)dP$ every one is at distance at most $(C+1)d$ by closing, including a label with first entry exactly then. Their combined length at that common time is bounded by (13.3) with $m=a,R=C+1$. At all earlier times their combined length is no larger by noncontraction. This uses a common observation time, without adding lengths observed at different times.
