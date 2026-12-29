# Round 13 · Localization, stretching and growing finite sets

**PROVED** in this round, with $P=1/(1-v)$ and $p=\lceil P\rceil$.

* [Part A](13a-cancellation.md) proves the cancellation suggested in the follow-up. At the first hit after a straight start the full front has length $d(4P+4\sqrt{2P}+O(\log P))$. The eligible angles for reaching $d/2$ have $|\sin(\alpha/2)|\le 2^{-P}/\sqrt{2P}$. The integrated length at last entry is asymptotic to $d\sqrt{1-v^2}$.
* [Part B](13b-disk.md) bounds the total front length inside a fixed disk before a fixed fraction of $dP$ for **arbitrary** steering, independently of speed.
* [Part C](13c-clusters.md) proves that fast close approaches under arbitrary steering can only involve an exponentially small set of initial angles in a bounded number of clusters. It strengthens the common-alignment error of [round 5](05-lower.md) from $\exp(-cP^{1/6})$ to $\exp(-cP)$ at fixed range budget, and gives a lower bound when the number of starting labels grows. Constants and thresholds in these statements are explicit in the linked proofs.

| Range | Best lower for $T/d$ | Best upper for $T/d$ | Status |
|---|---|---|---|
| All speeds, circle | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED with QUOTED inputs [round 7](07-lower.md) |
| $v\uparrow1$, circle | $(C_{11}-o(1))P^2$ | $U_{12}=(V/v)(Cp\log p\log\log p)^p$ | PROVED [round 11](11-lower.md), [round 12](12-upper.md) |
| $v\downarrow0$, circle | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |
| $0<v\le1/2$, circle | first row | also $U_8$ and the quoted slower-speed bounds in [baseline](00-baseline.md) | PROVED and QUOTED |
| $N$ equally spaced directions, all $v$ | $\max(1,10^{-4}\min(\log N,\log P))P$ and the separation bound | $C(N)P$ | PROVED here and [round 4](04-upper.md), $C(N)$ not computed |
| Early collinearity or long straight leg | see [round 9](09-lower.md) and [round 7](07b-prefix.md) | no new restricted-class upper | PROVED for indicated classes |

Here the finite-set row uses $T_N/d$. The standard separation bound for that row is $P(1+2(N-1)\sin(\pi/N))$, from the first-hit time and the minimum chord between consecutive hits in chronological order, by [round 1](01-lower.md).

## HEURISTIC selection and attempted refutations

1. Integrated straight-run length at first contact is asymptotic to $4dP$, 95%. Two long arms suggest the answer. Extra bearing folds could increase the coefficient. This tests a proposed route to an exponential lower bound.
2. A disk of fixed radius away from first possible contact contains bounded total arclength for all steering, 60%. Backward analytic continuation might bound the crossing count. A long spiral through the disk would refute it. It would extend the cancellation beyond straight headings.
3. All labels reaching a fixed smaller radius by time $CdP$ start in boundedly many exponentially short arcs, 75%. The closing identity provides a long interval with small energy. A history rotating through many directions with disjoint bad times for different labels is the main test. This would make the constant in the finite-list result quantitatively dependent on list size.
4. Exponential closeness alone prevents all folding of the two high arms on later quiet intervals, 20%. Angles near the first label can be even closer together than the approximation error. Success would open a route to a superquadratic lower bound.

The first three statements survived. The moving-frame estimate was needed because a long small-energy interval does not make the **absolute** direction nearly constant. Part A applies before and at contact, parts B and C use a positive range floor. Their estimates are unaffected by circular motion, waiting or rapid velocity changes. For two or three labels (13.8) adds nothing over the trivial first-hit bound. For fixed $v$ and very large $N$ the lower bound saturates. It does not diverge at any fixed $v$. For $v\downarrow0$ the large-$P$ threshold in part C simply fails, and (13.8) is weaker than closing. The rescalings of position and time in parts B and C keep the speed bound unchanged.

## Checks, failures and ranking

* **REFUTED** for the suggested straight-run mechanism, a lower bound based on integrating a uniform stretch factor $2^{v/(1-v)}$ over a positive angular interval. The interval shrinks even faster than the reciprocal of this factor. The first-run stretching calculation by itself does not decide any of C1–C3.
* **Abandoned** as a general proof, replacing a sufficiently thin fold by a single graph. The estimates of part C have constants depending on the range floor, and the spacing of true starting angles within an active cluster can be smaller still. Removal of such folds requires another argument, for example one preserving winding around a protected interior point.
* **PROVED qualification.** Exponential localization is consistent with substantial integrated cost after the near approaches. Part A exhibits a small set of labels with length of order $d/\sqrt P$ at grazing and order $dP$ at the first hit. It would be wrong to use the former as a uniform bound through the latter.

**HEURISTIC ranking after proof.**

1. $\log(T/d)\le p\log p+O(p)$, 80%. Iterating a smooth angular map with a slow exit and a distinct attracting direction could produce the relative analytic radii required for the last power substitution. An unavoidable growing coefficient in the remainder divided by $p$ refutes this.
2. $T/(dP^2)\to\infty$, 70%. A bounded-budget path would need to separate the two material occurrences on long, nearly aligned intervals. A quadratic construction refutes it.
3. C1, $\log(T/d)\le CP$, 50%. Exponential angular distortion with analytic control after taking a $p$-th root would suffice. Superexponential growth refutes it.
4. C3, a universal cubic lower bound, 40%. Quantitative control as the allowed budget grows is still missing. An $o(P^3)$ upper bound refutes it.
5. C2, $\log(T/d)=\Theta(P)$, 25%. A polynomial upper or a superexponential lower would refute it.

**Most important missing lemma.** Show that two material occurrences enclosing a protected interior trajectory have to separate under one late angular alignment, with enough control on the time or the cost of a reversal. Next, attack the extra logarithmic losses on the upper side by using the distance to the final endpoint in the analytic estimates.
