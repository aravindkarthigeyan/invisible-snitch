# Round 29B · The time at which two departing arcs separate

**PROVED under the bounded-budget setup of [part A](29a-launch.md).** We count the possible separation times on the scale $P\log P$. The clock determining separation is the integral of the reciprocal range. This is the step which turns local stretching into a restriction on an interval of labels.

Keep $0<\alpha<b_0<b,\ b_0<\beta<B$ fixed. Write $L=K+1$. Put
$$
 t_\sigma=P(\beta+\sigma\log P),\qquad 0<\sigma<L+1.
$$
Use $t_{\rm obs}$ for an earlier aligned observation between $\beta P$ and these times, to be specified. All positions and radii in this part are divided by $P$ except where stated. Ignore arbitrarily small fixed positive losses in the measure of the sets of launch times, to be sent to zero at the end.

## A compact collection of material intervals

Take compact subsets of the full-measure sets of special launches in $(\alpha,b_0)$ and generic launches in $(b_0,\beta)$, losing at most $\eta$ in each. Require the conclusions of part A and continuity of $Q$ there, by Lusin's theorem, as in [round 15](15-lower.md). The limiting branch parameters are interior continuity values of the monotone selection functions. Cover by finitely many closed material intervals in the interiors of the respective branches on which the range at $\beta$ has a positive floor, with selected limiting parameters inside the open interiors. This is possible by compactness and the Lipschitz spatial parametrizations. These intervals refer to the normalized arclength parameters at $\beta P$ in the approximating problems. Uniform convergence gives a common floor $2c>0$ on them for large indices. On a compact set of continuity points of a monotone limit, convergence of the monotone functions is uniform there, by covering with finitely many pairs of continuity points of small intervening oscillation. Thus the selected labels lie inside the indicated intervals eventually. Merge overlapping intervals on each branch. If needed enlarge the collection by the finite pairs of generic bracketing intervals for almost all the late $Q$ values as in round 15, still with the stated properties after decreasing $c$.

In more detail, for the generic subset keep a compact set $A$ of two-sided accumulation values in its $Q$ image of length at least $2(\beta-b_0)-3\eta$. Take the finitely many strict brackets of round 15 on the two generic branches. Use the whole finite collection for subsequent limits. At any fixed $M>\beta$ the scaled positions converge uniformly on every interval by the absolute-position equation. The limiting ranges for every parameter increase to values bounded by $K$ by closing, and limiting differences of bearings tend to zero as $M\to\infty$ by the square integrability and Lipschitz argument of (15.4). It suffices here to choose times of simultaneous approximate alignment. For simultaneous alignment on the entire collection we use noncontraction.

The length of each image at any later common time of survival is at most $K$ by chronological separation and the length estimate of [round 3](03-lower.md). This holds also on each limiting finite-time curve by lower semicontinuity. In the limit choose a long interval $[M_1,M_2]$ and a net of consecutive points along each curve at **its end** with spatial mesh $\epsilon c$ in arclength, of number bounded independently of $M_2$. By noncontraction it is a spatial net throughout this interval. Each such limiting trajectory has $\int|e-u_0|^2\le2K$ there, so averaging and then the range floor give simultaneous alignment to within $O(\epsilon)$ at one time in the interval if it is sufficiently long. The limiting brackets hold for every sufficiently late time. In this way choose a sequence of fixed limiting aligned times tending to infinity with errors tending to zero. Diagonalize in $P$ so that $t_{\rm obs}=PM_P$ uses these successive times, $M_P\to\infty$, $M_P=o(\log P)$, and the prelimit positions at each such time differ uniformly on the intervals from their limiting finite-time positions by $o(1)$. Arrange in addition that the actual selected positions differ from their **limiting-parameter** positions at that time by $o(1)$ uniformly on the retained compact sets. This is possible by uniform parameter convergence there followed by continuous dependence at each fixed time. In particular their observed radii converge pointwise to $Q(s)$.

All selected intervals have range at least $c$ up to $t_{L+1}$ from $\beta P$ for large indices by closing. At $t_{\rm obs}$ each $y\in A$ occurs at two distinct generic labels and, except for a null set of $y$, these occurrences have distinct limiting normalized hit times along every further subsequence where the times converge. This is [round 25A](25a-determinant.md) with the cross-family distance floor explained in part A. The selection of a subsequence in that lemma is made here. It will stay in force.

## An analytic coordinate from after the separation

Use the moving alignment lemma of [round 13C](13c-clusters.md) beginning at $t_{L+1}$ and lasting, for example, $(c/4)P^2$ physical time. All the labels still survive and their scaled ranges are in $[c/2,K]$ there. In the lemma use space and time units $cP$, so $D=P/4$ and take the lemma's $K$ to be $\max(1,K/c)$. The size conditions hold eventually. Scaling the output back to our units gives a continuous parameter $q$ on each material interval, a common later time and one common ray at that time. From position $qw$ on the ray the trial trajectory differs from the corresponding actual one by at most $e^{-c'P}$ at $t_{L+1}$ and **all the way back to $\beta P$**, for some $c'>0$ independent of the labels. This backward extension follows by nonexpansion and the common floor. It is important that the accuracy is obtained at a time after every $t_\sigma$ in use.

For clarity the total variation of $q$ on each interval is at most $2K$ in our units. For nearby matched values use (13.7) between the two trial trajectories on the shooting block $[a,b]$ of that lemma. Their terminal distance in lemma units is $|\Delta q|$ in the corresponding units, their range floors are uniform, and the integral for the first trial is $\le.001$ as proved there. Thus for $|\Delta q|$ sufficiently small the difference of their ranges at $a$ has modulus at least $|\Delta q|/2$. These ranges equal the two actual ranges there by the matching condition. Refine partitions using continuity and bound the variation by twice the actual length at $a$. This uses only a local comparison between trials. No global one-to-one property of the assignment is needed.

On each closed material interval the image of $q$ is a compact interval $J_P$. Pass to limits of its endpoints for the finite collection, writing $J$ for the respective limits. For the special launches take pointwise subsequential limits $q_\pm(s)$ on the retained set. Indeed $q$ has the variation bound just proved, the index is monotone on each branch, and one can extend over the finitely many gaps in material coordinates by linear interpolation and by constants at the ends. The composed functions on the launch interval are uniformly bounded and of uniformly bounded variation. Helly selection follows by writing each as a difference of two bounded nondecreasing functions and selecting also at their countably many discontinuities. One can use the resulting bounded variation functions off the retained set as well.

At every $t\in[\beta P,t_{L+1}]$ the trial position $B_{P,t}(q)$ is analytic on a uniform complex neighborhood of all the $J_P$ with uniform bounds, by the floor, reverse contraction and [round 5](05-lower.md). The trial maps on overlaps agree, being the same reverse flow. Real increments between any two centers are nonexpanding. On a smaller neighborhood the radii are analytic too, using the positive branch of the square root of the bilinear square. After extraction let $B_\beta$ be the limiting position map at $\beta P$, with convergence of derivatives on smaller neighborhoods. Then
$$
 B_\beta(q_\pm(s))=Z_s. \tag{29.4}
$$
On the retained set each $q_\pm$ is injective by (15.4). At almost every such $s$ both $B_\beta'(q_\pm(s))$ are nonzero and parallel to $\partial_s Z_s$, since the bounded variation functions are differentiable a.e. and the chain rule in (29.4) applies at density points by taking increments within the set.

## Limiting aligned radii on the logarithmic time scale

There is a full-measure set of good $\sigma\in(0,L+1)$ with the following simultaneous conclusions. At each good $\sigma$ the trial radii at $t_\sigma$ converge uniformly on the limiting real intervals (using the fixed neighborhood at endpoints) to $R_\sigma(q)\in[c,K]$, decreasing $c$ once if necessary. All bearings there differ by $o(1)$. The $R_\sigma$ are real analytic with a common positive width and common bounds. They are nondecreasing in $\sigma$ at each $q$.

Here are the extraction details. For countably many dense real $q$ including interval endpoints take fixed trial arguments eventually in the common neighborhood, within $o(1)$ of the real $J_P$. Their actual trial ranges differ by $o(1)$ from some matched member uniformly in time by reverse contraction. Corrected ranges including the additive $\sigma\log P/P$ are nondecreasing and bounded. Use Helly selection and remove the countably many jumps. The real Lipschitz bound gives simultaneous uniform convergence at these times on the intervals, and compactness of bounded holomorphic functions gives the analytic extensions (for a singleton interval use subsequent extraction at any countable list of required times). For any pair from the dense list the $L^2(d\sigma)$ norm squared of the difference of bearings is $O(1/\log P)$ by the energy estimate on the scaled time interval of length $(L+1)\log P$. Subsequence selection and the same net argument using reverse contraction in $q$ give the assertion about bearings a.e. A further extraction may fix analytic limits on the full common complex neighborhoods at any chosen countable dense list of good times. A real interval with nonempty interior already determines its analytic limit there. The selected occurrences used below can be restricted to nondegenerate intervals, since the image of each $q_\pm$ in a singleton accounts for at most one $s$.

By noncontraction the absolute differences of $R_\sigma$ do not decrease with good $\sigma$ and dominate all earlier scaled spatial distances in the limit. By [round 3](03-lower.md), **if two such radii reverse their strict order between good times, their difference grows in modulus by at least a factor $F$**. Apply monotonicity of the ordered chord with the order chosen to make the initial normalized range difference $-1$ and the final one $+1$. The two alignments are all that is needed at the endpoints. These facts hold for the corresponding true labels with convergent arguments, since the errors vanish.

## A clock with an exact threshold

For a typical retained $s$ write $q_+=q_+(s),\ q_-=q_-(s)$ and
$$
 A_\sigma^\pm=\int_0^\sigma\frac{d\lambda}{R_\lambda(q_\pm)} .
$$
Use arbitrary measurable values in $[c,K]$ at the omitted times. We prove that the initial interval of good times of equality $R_\sigma(q_+)=R_\sigma(q_-)$ ends at some $0<\tau(s)\le K/2$ and
$$
 A_{\tau(s)}^+=A_{\tau(s)}^-=\tfrac12. \tag{29.5}
$$

Choose a real linear projection $\ell$ onto a unit direction nonorthogonal to $\partial_s Z_s$. At $\beta P$ modify the **minus trial argument** so that $\ell B_{P,\beta P}$ agrees exactly with its value at the plus trial argument of this launch. The derivative at the limiting minus argument is nonzero. The inverse function theorem with uniform neighborhoods (or the scalar mean value theorem on a small interval) gives a modification $O(P^{-1/2+o(1)})$ by (29.3) and exponential accuracy. The real analytic extension permits a displacement past an endpoint. The resulting minus point moves along a chord whose direction tends, modulo sign, to the tangent in (29.4), whenever the displacement is nonzero. By (29.3) the distance at $\beta P$ of this new pair is still
$$
 P^{-1/2+o(1)}. \tag{29.6}
$$
The two limits $q_\pm$ cannot agree, since otherwise the projection would already be one-to-one near their common limit, forcing the modified pair to coincide. At every later $t_\sigma$ the displacement caused by the modification tends to zero by reverse contraction from the common terminal ray. In particular all good-time limiting radii and distances are unchanged.

For this pair the logarithm of the distance can increase from $\beta P$ to $t_\sigma$ by at most
$$
 \left(\tfrac12(A_\sigma^++A_\sigma^-)+o(1)\right)\log P .
$$
Indeed use the chord estimate $D'\le(v/2)(1/r_++1/r_-)D$ for the scalar distance in time units of $P$, then bounded convergence of the reciprocal radii. Thus at any good time of unequal limiting radii
$$
 (A_\sigma^++A_\sigma^-)/2\ge1/2. \tag{29.7}
$$

At a good time of equality the two modified positions at $t_\sigma$ are $o(1)$ apart. Let $B_P$ be the two-dimensional reverse flow from there to $\beta P$, and $f_P=\ell B_P$. On a fixed ball about the plus position all maps are defined with uniform bounds through second order by the uniform floor and complex contraction. At the center the gradient of $f_P$ has norm bounded below by a positive constant. Indeed compose with the trial trajectory map $q\mapsto B_{P,t_\sigma}(q)$, of derivative at most 1 by reverse contraction. The composition has derivative tending to the nonzero $(\ell B_\beta)'(q_+)$. Therefore, as in [round 25A](25a-determinant.md), the modified positions with equal projection are joined on one level graph of $f_P$ of length $o(1)$ on which the gradient is bounded below. One may rotate the coordinates along the gradient separately for each index, using the uniform second derivative bound. On this short graph the reverse histories differ from the plus history by $o(1)$ throughout. Thus uniformly on it,
$$
 |\det DB_P|=\exp\left(-v\log P\int_0^\sigma\frac{d\lambda}{r_P(\lambda)}\right)
     =P^{-A_\sigma^++o(1)} ,
$$
by the same trace formula as (25.2) and bounded convergence. The derivative of $B_P$ on a unit level tangent has norm $|\det DB_P|/|\nabla f_P|$ because $\ell$ has unit norm. Its integration and (29.6) force
$$
 A_\sigma^+\le1/2 . \tag{29.8}
$$

Once unequal the limiting radii stay distinct. By (29.7), equality holds at small positive good times because both reciprocal integrals are at most $\sigma/c$. By (29.8) it cannot persist past $K/2$, since the integrals are at least $\sigma/K$. Taking limits from the two sides gives (29.5) by continuity of the integrals and equality up to the split. The value at the exact instant is immaterial.

## Countably many times and compulsory order changes

For almost every retained $s$, $\tau(s)$ belongs to a **countable** set. Work on countably many local charts of the relation $\ell B_\beta(q_-)=\ell B_\beta(q_+)$ where both derivatives are nonzero, using a countable dense choice of projection directions. These charts suffice by (29.4), the scalar analytic inverse theorem and second countability. Write $q_-=\phi(q_+)$ on such a connected open interval. Endpoints of nondegenerate limiting argument intervals may be discarded by injectivity. Shrink charts to lie in the respective interval interiors. Fix a countable dense list of good times. On a chart each difference
$$
 R_\sigma(q)-R_\sigma(\phi(q))
$$
for this list vanishes identically or has at most countably many zeros. Remove the exceptional zeros of the latter type, costing at most countably many $s$ by injectivity. The equality pattern on the dense list now depends only on the chart, and determines the end of the initial equality interval. This proves countability. The sets of times $s$ in each group are measurable by the dense-time test and measurability of the arguments.

Within any group of common end time $\tau$, write $Y(s)=R_{\tau^-}(q_+(s))$ for the monotone left limit along good times. This is also the minus limit. For any **two different** $s,s'$ in this group, at every good time before $\tau$ the radii differ by at least $|Z_s-Z_{s'}|>0$. They must take both possible orders there. Otherwise the two integrals in (29.5) for these launches would be strictly ordered. Thus an order reversal and [round 3](03-lower.md) yield
$$
 |Y(s)-Y(s')|\ \ge\ F |Z_s-Z_{s'}|. \tag{29.9}
$$
For each $s$ in the group the two actual occurrences give distinct limiting hit times along any further subsequence on which the times converge. Use any good time strictly after $\tau$ when their limiting radii differ, followed by noncontraction and closing. There is no need for a uniform lower bound on the difference of their times.

Continue with [the simultaneous count](29c-count.md).
