# Round 13C · Exponential localization without prescribed headings

**PROVED.** Use $P=1/(1-v)$, and $j,k$ as in [part B](13b-disk.md). Fix $0<\lambda<1$, $R\ge1-\lambda$. Put
$$
 m=1-\lambda,\quad K=(R+1)/m,\quad D=\lambda P/m,\quad
 E=\frac{D}{10^{14}K^2},\quad J=j(2K),\quad k=k(2K).
$$
If $D\ge10^{31}K^2$ and $E\ge10k$, then the set of initial labels of range $\le Rd$ at time $\lambda dP$ can be covered by at most $Jk$ disks centered on the initial circle, each of radius
$$
 md\,\exp(-E/(4k)). \tag{13.4}
$$
This holds for arbitrary paths and any subset of starting labels. In particular for fixed $\lambda,R$ the angular measure is at most $2\pi Jk\,m\,\exp(-E/(4k))$. The same conclusions with $\lambda=1-a$ and $R=C+1$ apply to **all** labels ever reaching $ad$ by $CdP$ for fixed $0<a<1$ and $C\ge1$. Compare the precise one-cluster straight-run width in [part A](13a-cancellation.md). No bound on the number of connected components of the set inside a covering disk is asserted.

## PROVED · A moving alignment estimate

Here and in the rest of this part the two uses of $k$ as a function and as its fixed value $k(2K)$ are distinguished by the argument. In the following lemma use any units scaled equally in space and time. Let a nonempty compact family of trajectories have ranges in $[1/2,K]$ throughout an interval $[0,D]$, with $K\ge1$, $D/P\le K$, $D\ge10^{31}K^2$, $E\ge\log K$. In particular $v\ge.9$. Write $X=S-H$, $u=H'$, $r=|X|$, $e=X/r$. There exist an intermediate time $b$, a unit direction $w$, and a continuous scalar $q\in[0,2K]$ on the family such that the solution traced backward from $qw$ at $b$ exists to time 0 and approximates the respective true starting position with error $\le e^{-E}$. Its range is at least $1/4$ throughout. The endpoint map $B(q)$ at time 0 is 1-Lipschitz on the set of such $q$ and holomorphic in the complex $1/100$ neighborhood, with complex increments at most the argument increment from each real center. No connectedness of the family is needed.

**Selecting a block.** The maximum of $r+t/P$ over the family is nondecreasing with total increase at most $2K$. Divide $[0,D]$ into $\lceil2\cdot10^{12}K\rceil$ equal blocks. On one block $[a,a+2L]$, $L\ge D/(6\cdot10^{12}K)$, that maximum increases by at most $10^{-12}$. Use a maximizing trajectory at $a$ as reference, with subscript 0. On the block, every range satisfies $r\le r_0+10^{-12}\le2r_0$ and
$$
 \int |u-e_0|^2\le 2\int(1-u\cdot e_0)\le 2\cdot10^{-12}.
$$
For any other member the corresponding integral of $|u-e|^2$ is at most $4K$. Thus at some time in the second half $|e-e_0|^2\le9K/L<10^{-14}$, with the time possibly depending on the member.

To carry this backwards despite possible rotation of $e_0$, put $C=e\cdot e_0$, $g_0=|u-e_0|$. Differentiating a.e. gives
$$
 C'\le-\frac{1-C^2}r+g_0\sqrt{1-C^2}\left(\frac1r+\frac1{r_0}\right)
 \le -\frac{1-C^2}{2r}+9g_0^2.
$$
Indeed $e'=-(I-ee^\top)u/r$ and $r\le2r_0$, $r\ge1/2$. Integrate up to that member's good time. On the first half $[a,b]$, $b=a+L$, all members simultaneously satisfy
$$
 1-C<3\cdot10^{-11},\qquad
 \int_a^b\frac{1-C^2}{r}\le6\cdot10^{-11},\qquad
 \int_a^b\frac{|u-e|^2}{r}\le 10^{-9}. \tag{13.5}
$$
The last bound follows from $|e-e_0|^2=2(1-C)$ and $C>0$. Moreover $2(1-u\cdot e)=|u-e|^2+1-|u|^2$ with $\int(1-|u|^2)\le 2\cdot10^{-12}$. Integration of $(\log r)'\le (1-u\cdot e)/r$ gives $r(t)\ge.99r(b)$ on the first half.

**A range versus distance estimate.** For two nonzero solutions write $Y=X_1-X_2$, $d_{12}=|Y|$, $R_{12}=r_1-r_2$, $Z=e_1-e_2$. Direct differentiation gives
$$
 d_{12}^2-R_{12}^2=r_1r_2|Z|^2,\quad
 (d_{12}^2)'=v(r_1+r_2)|Z|^2,\quad
 |R_{12}'|\le |u-e_1||Z|+\tfrac12 |Z|^2. \tag{13.6}
$$
The last term uses $e_1\cdot Z=|Z|^2/2$. Hence on any subinterval $[s,t]$ with ranges $\ge c>0$, writing $I_1=\int_s^t |u-e_1|^2/r_1$,
$$
 |R_{12}(t)-R_{12}(s)|
 \le \sqrt{I_1/v}\ d_{12}(t)+ d_{12}(t)^2/(2vc). \tag{13.7}
$$
This follows by weighted Cauchy–Schwarz and integration of the middle identity. If $R_{12}(a)=0$ and the right side of (13.7) is at most $.1d_{12}(t)$ for every $[a,t]\subset[a,b]$, the middle identity shows
$$
 (d_{12}^2)'\ge .99v(1/r_1+1/r_2)\,d_{12}^2 .
$$
In particular if both ranges are $\le2K$ we may use $d_{12}(a)\le e^{-L/(4K)}d_{12}(b)$. This argument uses no differentiability of $u$ and no fixed frame.

**Shooting.** Set $w=e_0(b)$. For a given true member with $r(b)=r_b$, consider backward solutions from $qw$ for $|q-r_b|\le.01r_b$. Their terminal distance from this member is at most $.011r_b$ by (13.5). By nonexpansion in reverse, the bound persists, so all these solutions exist back to $a$ with ranges $\ge.97r_b$ and $\le2K$. Between the true and any trial solution, (13.5) and (13.7) bound the range-difference change by $.01d_{12}(t)$ on any subinterval of $[a,b]$. Thus the trial range at $a$ minus the true range changes sign between the two terminal extremes. There is a matching choice by continuity.

It is unique on the trial interval. For any trial label $\ell$ we have
$$
 \int_a^b |u-e_\ell|^2/r_\ell\le .001 .
$$
Indeed expand by the triangle inequality squared relative to the true member, use $r/r_\ell\le2$ and
$\int |e-e_\ell|^2\le (.011r_b)^2/(.9\cdot.97r_b)$ from (13.6). For two trials $d_{12}(b)\le.02r_b$, so (13.7) now bounds the change by $.1d_{12}(b)$. Since at $b$ their range difference has modulus exactly $d_{12}(b)$, the range at $a$ is strictly increasing with $q$. Continuous dependence and uniqueness give continuity of the matching $q$, including when the true member varies.

For the matched choice the exponential estimate following (13.7) applies with the true member first. In particular $d_{12}(a)\le K\exp(-L/(4K))\le e^{-E}$ by $L/(4K)\ge4E$ and $E\ge\log K$. Continue the matching trial backward to time 0 by nonexpansion and the true range floor. This proves all the assertions of the lemma, including the complex extension by the calculation of [round 5](05-lower.md). For immediate applicability of the lemma one may take the family closed even if the actual labels of interest form only a subset.

## PROVED · From near intersections to the covering

Use length and time units $md$ so that the initial radius is $A=1/m$ and the scaled observation time is $D$. The labels under consideration satisfy $1\le r\le K$ throughout $[0,D]$ by closing applied in both time directions as inequalities along the true solution. Take the closed family of all labels in the disk at $D$. Apply the lemma. At the intermediate time $b$ use the line through Harry in direction $w$ in [the propagation test](13b-disk.md), with $M=2K$. Its auxiliary traces for the matching $q$ have $|F(q)|\le e^{-E}$ by the initial position error. The backward extensions for these centers reach radius $4h$ as in part B since the true range floor was 1 in these units.

Set $\Delta=e^{-E/(4k)}$. A family of labels separated in initial Euclidean distance by at least $\Delta$ has matching $q$ values separated by at least $\Delta-2e^{-E}\ge\Delta/2$ by nonexpansion. Divide $[0,2K]$ into at most $J$ intervals of length at most $h=1/256$. If one contains $k$ such values, center at one of them and interpolate $F$ on those $k$ nodes by a polynomial $Q$ of degree at most $k-1$. Throughout the $4h$ disk the Lagrange formula gives
$$
 |Q|\le k e^{-E}(10h/\Delta)^{k-1}\le e^{-E/2}.
$$
Divide $F-Q$ by the product of the $k$ linear factors as in part B. On the $h$ disk the bound on $|F|$ is
$$
 e^{-E/2}+(1+e^{-E/2})(2/3)^k\ \le\ \exp(-4\cdot 2^J).
$$
This contradicts the propagation test. Thus a maximal separated family has at most $Jk$ members. Its covering property gives (13.4) after rescaling. The angular estimate follows from $2\sin(\theta/2)\ge 2\theta/\pi$ for $0\le\theta\le\pi$, allowing both sides of the center. Finally a label reaching $ad$ by $CdP$ has the range bound at $(1-a)dP$ in [part B](13b-disk.md), which proves the cumulative assertion.

## PROVED · A finite-label lower bound

Write $T_N$ here for **equally spaced** labels on the circle. For every integer $N\ge2$ and every $0<v<1$,
$$
 \boxed{\quad T_N/d\ \ge\ 10^{-4}P\,\min(\log N,\log P).\quad} \tag{13.8}
$$
Consequently the best possible constant in the uniform $O_N(dP)$ result of [round 4](04-upper.md) grows at least logarithmically in $N$. This is a lower bound using a particular list. It does not impose separation on the lists used for the upper bound in round 4.

To prove it take any successful path and call its normalized deadline $BPd$, so $B\ge1$. If (13.8) fails for this path then $N,P>e^{10000B}$. All labels at $Pd/2$ have range at most $Bd$ by closing. Use $\lambda=1/2$, $R=B$, $K=2B+2\le4B$, $D=P$ in (13.4). Then $J\le2050B$, $k\le e^{1500B}$, $Jk\le e^{1600B}$, $E\ge e^{9900B}$, meeting both size requirements. In particular $e^{-E/(4k)}\le e^{-10000B}$. Each covering disk cuts an arc of angular measure at most $2\pi e^{-10000B}$, containing at most $1+Ne^{-10000B}$ equally spaced labels. The $Jk$ disks together contain fewer than $N$, a contradiction. The infimum over paths gives the result. The single-label case has zero right side and follows separately.
