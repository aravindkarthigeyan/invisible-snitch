# Round 13A · How much can exponential stretching actually cost?

**PROVED.** The proposed cancellation holds in an integrated sense on a unit-speed straight run. There are three different observations one can make, and they give different orders. Use $P=1/(1-v)$, $n=2P-1$, $N=n+1=2P$, $\omega=\arccos v$. Run from the center until the first hit at $t_*=Pd$. For $0<a<1$ let $A_a$ be the initial arc of labels whose range ever reaches $ad$ on that run. The label at the forward axis is included. Write $\mathcal L_a(t)$ for its material length at time $t$, using one-sided limits at the first hit.

| Observation | Estimate |
|---|---|
| Initial arc, $b_a=\sin^2(\alpha_a/2)$ at either endpoint | $a^{2P}/(2eP)\le b_a\le a^{2P}/(2P)$ |
| Last entry time $\tau_a$ into the range $ad$ by these labels | $2ad\sqrt{1-v^2}\le\mathcal L_a(\tau_a)\le 2ad(\omega+1/n)$ |
| First hit | $4adP(eN^2)^{-1/n}\le\mathcal L_a(t_*)\le4adP(1+\omega)$ |
| Whole circle at the first hit | $\mathcal L_1(t_*)/d=4P+4\sqrt{2P}+O(\log P)$ |

The first three estimates are uniform in $a$, including $a$ depending on $P$. The last error constant is not optimized. In particular at the common time when the central label reaches $ad$, the material length of the arc is already bounded above by the second-row upper bound, by noncontraction. There is a further expansion by order $P^{3/2}$ between grazing and the first hit. Thus **using the peak pointwise amplification as a multiplier of the initial circumference can be extremely misleading**. These results concern geometry at a given time. They give no path for the subsequent exact capture.

## PROVED · Exact threshold and monotonicity

Scale length and time by $d$. On the upper semicircle set $b=\sin^2(\alpha/2)$, $0\le\alpha\le\pi$. The exact straight equations of [round 2](02-upper.md), valid for real $P>1$, are
$$
 A=(1-b)z,\qquad B=bz^{-n},\quad r=A+B,\quad
 (x,y)=(A-B,2\sqrt{AB}),\qquad
 \delta=1-t/P=A-B/n+Nb/n. \tag{13.1}
$$
Here $z$ decreases from 1, and is positive before contact. In particular $r\ge z$. Thus $r\le a$ implies $b\le a^{n+1}$, exactly the argument in the question. The sharp condition is stronger.

For $0<b<1/N$ the minimum of $r$ occurs at $A=nB$, by differentiation or by $r'=v-x/r$. It occurs before $P$ by (13.1). For $b\ge1/N$ the minimum is 1 at time 0. The invariant $A^n B=(1-b)^n b$ gives at grazing
$$
 b_a(1-b_a)^n=\frac{n^n}{N^N}a^N,\qquad 0<b_a<1/N.
$$
The left side is strictly increasing on $[0,1/N]$, so the eligible labels are exactly $0\le b\le b_a$ on each side. Since $1\ge1-b_a\ge n/N$ and $(n/N)^n\ge e^{-1}$ by $\log(1+1/n)\le1/n$, this proves the bounds in the first row. In particular $|\sin(\alpha/2)|\le2^{-P}/\sqrt{2P}$ when $a=1/2$. For fixed $a<1$, the ratio of $b_a$ to the first-row lower estimate tends to 1, since $nb_a\to0$.

At every fixed time up to $P$, $r$ is nondecreasing in $b$. One direct proof uses
$$
 x+vr=1-2b+v-(1-v^2)t,\qquad r'=2v-(1-2b+v-(1-v^2)t)/r .
$$
At a positive equal range the larger $b$ has the larger derivative. This gives strict order for $t>0$ by first crossing and it passes to the endpoint. Also the bearing $\theta$ from the forward heading is increasing in $b$. Indeed at $0<b<1$, implicit differentiation of (13.1) gives
$$
 \frac{\partial_b z}{z}=\frac{z^{-n}+nz-N}{nr},\qquad
 2b(1-b)\partial_b\log\tan(\theta/2)
 =1-N b(1-b)\frac{\partial_b z}z
 =\frac{\delta+Nb(1-\delta)}{r}>0. \tag{13.2}
$$
We used $\tan(\theta/2)=\sqrt{b/(1-b)}\,z^{-P}$. These orderings make an integrated estimate possible. Over any part of this semicircle, the length is at most the radial increase plus the largest radius times the change in bearing, by inserting intermediate points at constant radius in every partition. No bounded derivative at the contact label is needed.

## PROVED · Length at the two times

At the grazing time $\tau_a$ of $b_a$, the angle is $\omega$, and $\delta=a(1-1/n)+Nb_a/n$ by (13.1). This is the last first entry since the other labels have range at most $a$ by radial ordering and started at 1. The central range is $\delta$. Apply the length estimate to both sides. The distance between the endpoints is $2a\sin\omega$. This proves row two, and hence $\mathcal L_a(\tau_a)\sim 2ad\sqrt{1-v^2}$ uniformly as $v\uparrow1$ after restoring units.

At time $P$ the central range is zero. By (13.1) the endpoint now satisfies
$$
 B=n(1-b_a)z+Nb_a,\qquad r=N((1-b_a)z+b_a).
$$
At grazing $z=na/(N(1-b_a))$, so now $r\le na+Nb_a\le Na$. Since $B\le Na$ the lower estimate on $b_a$ gives $z\ge a(eN^2)^{-1/n}$, whence $r\ge Nz$. The limiting bearing at $b\downarrow0$ is $\pi-\omega$. Indeed $z\to0$ and $B/A\to n$ by the first-stop equation, or use the chart of round 2. The angle traversed on each side at time $P$ is therefore at most $\omega$. Each side has length at least its endpoint radius and at most $(1+\omega)$ times that radius. This proves row three. The length of the image agrees with the integral of the norm of the material derivative on the open arcs by compact exhaustion, smoothness away from the hit and continuity up to it.

For the whole circle the radius at the antipode is $N$. Thus $\mathcal L_1(P)\le2N(1+\omega)$. For the reverse asymptotic estimate suppose $N\ge4$ and take the point $z=N^{-2/n}$ on each arm of the chart in round 2. Its radius $r_0$ is at least $Nz$ by the same formula, and its angle $\beta$ from the reversed axis satisfies
$$
 \beta=2\arctan(\sqrt{1-1/N}/\sqrt n),\qquad
 0\le\omega-\beta\le 2/(N\sqrt n).
$$
Here $\omega=2\arctan(1/\sqrt n)$. On each arm count the chord from the origin to this point and then the transverse displacement to the antipode. This gives
$$
 2N(1-2\log N/n)\big(1+\sin\omega-2/(N\sqrt n)\big)
 \le\mathcal L_1(P)\le2N(1+\omega).
$$
Indeed the first factor in parentheses is positive for $N\ge4$. Since $N=2P$ and $\sin\omega=\sqrt{2/P-1/P^2}$, this proves the fourth row.

## Checks and limitations

* **PROVED** at small speed as well. When $v\downarrow0$, the estimates at a fixed $a<1$ remain finite, and the exact threshold tends to the ordinary straight-line tangency threshold. Only the asymptotic equivalents use $v\uparrow1$.
* **REFUTED** as an inference from this calculation, exponential pointwise amplification forces exponential front length on this run. In fact the whole front length before contact is bounded by its value at contact by pairwise noncontraction. The angular width, the length at grazing and the final length are different quantities.
* **HEURISTIC.** The calculation favors testing polynomial constructions. However even these short fronts have an obstruction to a quadratic deadline by [round 5](05-lower.md). A real issue is the analytic compatibility of both arms under one continuation of Harry's path. Neither exponential nor polynomial time for the circle follows from the length calculation.
