# Round 29C · Counting separated groups without charging the same time twice

**PROVED under the hypotheses of [parts A](29a-launch.md) and [B](29b-split.md).** Let $D$ denote the limit of the deadlines divided by $P^2$, along a convergent subsequence. We prove
$$
 D\ \ge\ 2(1+F)\big(F b+E(1-b)\big). \tag{29.10}
$$
Here $P=1/(1-v)$, $F=\exp(\pi/\sqrt3)$ and $E=F^{2/3}$. For $b=0$ this follows from (29.1). For $b>0$ choose $0<\alpha<b_0<b$ and $b_0<\beta<B$.

## Selecting finitely many intervals of the separation clock

Keep finitely many groups of special launches from part B, of combined measure at least $b_0-\alpha-2\eta$. This is possible by countability and the measure loss stipulated there. Order their distinct times as $\tau_1<\dots<\tau_n$. In each group retain a compact subset $S_i$ on which $Y$ is continuous, losing at most $\eta$ more in total, by Lusin's theorem. Put $E_i=Y(S_i)$, and put $E_0=A$ for the generic late launches. From (29.9) and the proof of (15.5) in [round 15](15-lower.md),
$$
 |E_i|\ge 2F|S_i|\quad(i>0),\qquad
 |E_0|\ge 2(\beta-b_0)-3\eta .
$$
Indeed $Y$ is injective within the group and the inverse on the pieces of (15.5) now has Lipschitz constant at most $1/(F(2-\epsilon))$. The sets $Q(S_i)$ and $E_0$ are pairwise disjoint by (15.4), since their sets of launch times are disjoint. Here the late and early selections use the same limiting fast trajectories and the same $Q$.

Use as coordinate 0 the range at $t_{\rm obs}$. For each $i>0$ use successively later good logarithmic times tending up to $\tau_i$ from below. Take them from the countable dense list and in disjoint ordered intervals about the respective left limits. For all these countably many observations one may take a common compact limiting set of records of labels in the finite collection. A record consists of the normalized first-hit time $\lambda=(t_{\rm hit}-t_{\rm obs})/P^2$, coordinate 0 and the ranges at the chosen times. To justify this, use the compact countable product of $[0,K]$ with a summably weighted product metric, taking closures before passage to a Hausdorff subsequence. For any finite list of times all selected intervals survive until them and $t_{\rm obs}$ precedes them eventually. In fact survival holds up to $t_{L+1}$, so even arbitrarily early logarithmic observations can be included. Every finite list of coordinates of a limiting record is approximable jointly by actual labels. Conversely every subsequential limit of actual records belongs to the limit set.

For each $i$ take the increasing left limit of its range entries in a record, denoted $x_i$, and denote the original coordinate 0 by $x_0$. These limits exist by closing, as the total possible range decrease in all these observations is $o(1)$ in scaled units. We have the following properties for every two records.

* $0\le\lambda\le D$. Each $x_i$ is determined by $\lambda$. In increasing order of $\lambda$, its signed increments divided by the time increment belong to $[-1/F,1]$.
* If $i<j$, $x_i$ is determined by $x_j$. In increasing order of $x_j$ its signed increments divided by the increment in $x_j$ belong to $[-1/F,1]$.

For the first statement use (15.3) at each fixed observation and take limits. For the second use alignment at both observations, noncontraction and the factor $F$ on any reversal as in part B. These are closed inequalities, so taking the left limits preserves them. In particular no continuity in the logarithmic time variable at the split itself is assumed.

Almost every level of $E_0$ is realized at two distinct $\lambda$ by part B. For each $y\in E_i$, $i>0$, there are two records at distinct $\lambda$ with $x_i=y$. Indeed take the actual two labels for $s\in S_i$ with $Y(s)=y$ and extract convergent records. Part B proves distinctness and gives $x_0=Q(s)$ for both. The second property forces this same $x_0$ in **every** record with $x_i=y$.

## The simultaneous variation estimate

Extend the map $\lambda\mapsto x_n$ to $[0,D]$ and each $x_j\mapsto x_{j-1}$ to the real line by continuity on the domain closure, affine interpolation on bounded gaps and constants outside. For $n=0$ extend $\lambda\mapsto x_0$ alone. These maps all have signed secant slopes in $[-1/F,1]$ by addition over gaps and domain points as in (15.3). Their compositions still do, since this interval is closed under multiplication. Write $X_i:[0,D]\to\mathbb R$ for the resulting continuous coordinates in terms of time. In particular $X_0$ factors through each $X_i$ even on interpolated gaps.

The compact sets $H_i=X_i^{-1}(E_i)$ are pairwise disjoint. In fact even at interpolated times with $X_i=y\in E_i$, $i>0$, the factorization forces $X_0$ to equal the value at an actual limiting record of that level. Thus $X_0\in Q(S_i)$, disjoint from all the other such values and from $E_0$.

For a compact set $E_i$ put $g_i(y)=\int_0^y {\bf1}_{E_i}(z)\,dz$. It is nondecreasing and 1-Lipschitz, locally constant off $E_i$. The signed slopes of $f_i=g_i\circ X_i$ are likewise in $[-1/F,1]$. Almost every level between 0 and $|E_i|$ occurs twice for $f_i$. Indeed $g_i$ maps $E_i$ onto that interval when it is nonempty of positive measure, and the possible exceptional null set of double levels has null image by Lipschitz continuity. By the weighted crossing argument of (15.2), the supremum over partitions of the sum of increases plus $F$ times the sum of decreases in modulus is at least $(1+F)|E_i|$. On the other hand the same sums are bounded above by
$$
 \int_0^D\big((f_i')_++F(-f_i')_+\big)\,dt\le |H_i|.
$$
Use absolute continuity, the one-sided slopes and local constancy on the complement of $H_i$. Consequently
$$
 D\ge\sum_{i=0}^n |H_i|
 \ge(1+F)\big(2(\beta-b_0)-3\eta+2F(b_0-\alpha-3\eta)\big).
$$
First remove the positive losses, then let $\alpha\downarrow0,\ \beta\uparrow B,\ b_0\uparrow b$. Since $B-b=E(1-b)$ this is (29.10). The argument does not require disjointness of the numerical level sets $E_i$ of different clocks.

## Optimizing the two bounds

By (29.1) and (29.10) the limiting deadline is at least the maximum of the two affine functions of $b$
$$
 C_{27}\big(b+E(1-b)\big),\qquad 2(1+F)\big(F b+E(1-b)\big).
$$
They are respectively decreasing and increasing and cross inside $[0,1]$. With $a=2(1+F)$ the minimum of their maximum is
$$
 C_{29}=\frac{C_{27}\,a E(F-1)}{C_{27}(E-1)+a(F-E)}. \tag{29.11}
$$
In particular $C_{29}>52.69$. For a rational check replace $F,E$ by the lower numbers $6.1336,3.35075$ in the two affine functions before minimizing. One may use $\pi>3.1415926$, $\sqrt3<1.732051$ and the positive exponential series through degree 16 for the two comparisons. For the lower bound on $\pi$ use $\pi/4=4\arctan(1/5)-\arctan(1/239)$ and the alternating series through powers 11 and 5 respectively, by the tangent addition formula. The resulting rational minimum exceeds $5269/100$ by cross multiplication. A sequence approximating the infimum with finite normalized liminf can be taken with a fixed budget $K$ as in part A, and no proof is needed for infinite liminf. Restoring similarity proves the asserted lower bound for the circle.
