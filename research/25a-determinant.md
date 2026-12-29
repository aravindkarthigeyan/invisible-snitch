# Round 25A · Distinct capture times survive the limit

**PROVED.** The conclusion below holds for any two families satisfying its hypotheses, allowing families with arbitrarily many components, with no assumption on the order of their hits. It uses area contraction on a full two-dimensional neighborhood in reverse time, even though the actual initial set is a curve.

Use $d=1$, $P=1/(1-v)\to\infty$, and a sequence of successful paths with deadlines at most $K P^2$ for some fixed $K\ge1$. Use the following two scales. In space divide by $P$. In time use $\theta=(t-t_0)/P^2$ after a possibly varying observation time $t_0$. Write $x=(S-H)/P$, $r=|x|$, so while alive
$$
 \frac{dx}{d\theta}=P(vx/r-u),\qquad r'\ge-1,
 \qquad u(\theta)=H'(t_0+P^2\theta).
$$
Assign to a survivor its first-hit time $\lambda=(\tau-t_0)/P^2$. This lies in $[0,K]$, and at every $\theta<\lambda$ the range is at most $\lambda-\theta$. For two survivors their distance at every common time before their hits is at most $|\lambda_2-\lambda_1|$, by noncontraction to the first of their hits and closing.

Suppose at observation two families of labels have ranges at least $c>0$ and **every cross-family pair** has distance at least $\exp(-BP)$ in the stated units, for fixed $B>0$. Then after passing to a subsequence, there is a set $N$ of measure zero such that the following holds.

> For $y\notin N$ one cannot have, along any further subsequence, cross-family pairs with exactly equal observed ranges $y_P\to y$ and with $|\lambda_{1,P}-\lambda_{2,P}|\to0$.

In particular there is no requirement of uniform macroscopic separation between the two families. The conclusion is simultaneous for all the specified pairs. The word **equal** in the hypothesis on $y_P$ is important.

## Pulling back a disk

Choose $0<\epsilon<c/10$ so small that
$$
 \tfrac12\log\frac{c-\epsilon/10}{3\epsilon}>B+1.
$$
Use the time grid of spacing $\epsilon/2$ in $[0,K]$. Each label has a grid time $g$ before its first visit to range $\epsilon$ at which it has range between $\epsilon$ and $2\epsilon$. In fact between the last $2\epsilon$ before the first $\epsilon$ and that first $\epsilon$ the elapsed time is at least $\epsilon$, by the bound on range decrease. All earlier ranges through $g$ are at least $\epsilon$.

Cover the closed disk of radius $2\epsilon$ by finitely many open balls of radius $\epsilon/200$. At each grid time and for each such ball use it if it contains the position of at least one first-family member as just described, with the stated history. Pass to a subsequence so this finite pattern is constant. For each used ball the map $B_P$ taking a position at $g$ back to time zero in the $\theta$ clock is defined on the **concentric complex ball of radius $\epsilon/25$**. Its values have norm at most $K+\epsilon$. Indeed one can use the actual first-family history in the ball as real reference. The distance of the complex terminal data to this reference is less than $\epsilon/20$. The complex contraction calculation of [round 5](05-lower.md) applies to both complex coordinates, since the reference has range at least $\epsilon$ at all times in question. The extra positive factor $P$ in the field preserves the sign. The Hermitian displacement stays at most its terminal value. The maps are holomorphic in the two coordinates by local Picard iteration away from zero. Along a further common subsequence they converge, with all fixed-order derivatives, uniformly on the smaller closed balls of radius $\epsilon/40$. This follows from Cauchy bounds, compactness and a diagonal extraction.

On the real part of each smaller ball the determinant satisfies
$$
 0<\det DB_P=\exp\left(-vP\int_0^g \frac{d\theta}{r(\theta)}\right)
 \le e^{-(B+1)P}. \tag{25.2}
$$
Here $r$ belongs to the history from the specified real argument of $B_P$. Indeed the derivative of normalization is $(I-ee^\top)/r$, whose trace in dimension two is $1/r$. The matrix variational equation and differentiation of the determinant give the equality, with minus sign for the inverse. One may use absolute positions to see that the spatial derivative of the field is continuous along each history for Lipschitz Harry. On each such history $r(0)\ge c-\epsilon/10$ and $r(g)\le3\epsilon$. Integrating $-(\log r)'\le 1/r$ and taking $v\ge1/2$ proves the inequality. This is where an arbitrarily large exponent is available, regardless of any intermediate increases of the range.

## A regular level cannot contain the pair

On each smaller real ball put $f_P=|B_P|^2$ and let $f$ be the smooth limit. Discard the positive $y$ for which $y^2$ is a critical value of $f$ on any of the open balls of radius $\epsilon/40$. These form a null set, since $y\ge c$ is the only range of interest. Here is a direct critical-value proof to specify the fact being used. At critical points with a nonzero Hessian entry, one first partial derivative has regular zero set locally a smooth curve. Along that curve use the one-dimensional critical-value assertion for the restriction of $f$. On a compact interval the image of the set where the derivative is zero is null by covering with the open set of derivative below $\eta$ in absolute value, summing the oscillations on its disjoint intervals and letting $\eta\downarrow0$. Countably many charts suffice. On the remaining critical set the first and second derivatives vanish. Inside any compact square with a neighborhood in the domain, cover by a grid of mesh $h$. Each small square meeting this set has oscillation $O(h^3)$ by Taylor's theorem about a point in the set and a bound for third derivatives. There are $O(h^{-2})$ squares, giving zero image measure. Exhaust the domain by countably many such compact squares. The constants in this null-set proof need no numerical values.

Suppose a pair as in the statement exists with $y$ retained. Pass to a further subsequence using a fixed grid time and a fixed ball for the first label, whose positions there converge to some $z$ in the closed ball of radius $\epsilon/200$. At $g$ the second is still alive, since the first has at least $\epsilon$ left in the clock and the two hit times differ by $o(1)$. Its position converges to the same $z$ by the distance estimate. Thus $f(z)=y^2$ and $\nabla f(z)\ne0$.

Rotate the real coordinates if necessary so that on a fixed small rectangle about $z$ one has $\partial_1 f_P\ge a>0$ eventually, by convergence in $C^1$. Shrink the vertical extent so the two vertical edges have $f_P$ strictly bracketing $y_P^2$ throughout. This follows by strict increase for the limit on the horizontal diameter, then continuity and uniform convergence. On each horizontal segment there is exactly one point of this level. The two label positions, being interior for large indices, are therefore joined along one graph with uniformly bounded derivative. On that graph, using $w$ for the second coordinate,
$$
 \left|\frac{d}{dw}B_P\right|
 =\frac{2|B_P|\,|\det DB_P|}{|\partial_1 f_P|}.
$$
Indeed multiply the derivative along the graph by $\partial_1 f_P$. This gives $\partial_1 f_P\,\partial_2 B_P-\partial_2 f_P\,\partial_1 B_P$, a quarter turn of $2B_P$ times the determinant, up to sign. By (25.2) the observed positions are thus at distance $O(e^{-(B+1)P})$, contradicting the separation assumption. The constant here can depend on $z$ and the rectangle. This proves the assertion.

## Referee checks

* One small determinant at a point alone would not work. Both points lie in the same regular-level chart with a fixed extent, and the determinant estimate holds **between** them on the full graph.
* The grid is fixed before taking the subsequence. Its finiteness uses the quadratic deadline. Arbitrarily many turns and waiting times still give the time on the range interval by closing.
* $B_P$ is a backwards solution map for short spatial perturbations at the grid time. These perturbed histories need only exist to the observation time. They are not presumed to be labels from the original circle or to survive past the grid time.
* The claim excludes a null set of ranges. It does not assert a lower bound uniform over all equal-range pairs or any particular chosen pair. The proof would fail for an arbitrarily small separation with no exponential lower floor.

Continue with [the application to the circle and the repeated charge](25-lower.md).
