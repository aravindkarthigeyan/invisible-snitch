# Round 12 · Three centers suffice

**PROVED, continued from [part A](12-upper.md).** Use the angular operation of (12.3) three times. In all rows below, the new mark means its actual transported bearing. The parameter $d_0$ only specifies the polynomial size of the waits.

| Operation | Center $c_*$ in current coordinates | $S$ | $d_0$ | $F_*$ |
|---|---|---:|---:|---:|
| 1 | $+c$ of (12.2) | $p^4$ | 2 | $p^2$ |
| 2 | image of $-c$ | $p^4$ | 70 | $p^2$ |
| 3 | right endpoint of the current interval | $L^2$ | 140 | $F$ specified below |

The intermediate bounds $O(p^{d_0+62})$ on the radii follow from (10.3) and allow the indicated changes of $d_0$. We now track the available complex radii. All interval lengths, analyticity and derivatives below refer to the normalized angular variables of part A. Denote the coordinates after the first two operations by $y_1,y_2$, the second center by $c_2$, and the third center by $c_3$.

First, near the first mark the ratio in (12.3) is bounded below by a constant by (12.2). Away from both marks it is also bounded below. Near the other mark the transferred radius is at least a constant times $(p^{-1}+|y+c|)/L$. Since $|y_1-c_2|\lesssim |y+c|/L$ there by (12.4), this gives
$$
 \boxed{\quad \delta_1(y_1)\gtrsim \min(L^{-1},(p L)^{-1}+|y_1-c_2|).\quad} \tag{12.6}
$$
Only (12.6) is needed. The distance from $c_2$ to the left end is $O(1/L)$ by (12.4) all along the initial segment to $-c$. It is bounded below by a positive constant times $1/L$ by the other direction of (12.4). Its distance to the right end is bounded below by a constant because the original two ends map to opposite sides of the first center and (12.4) also bounds the absolute values away from zero there.

Next put $d=|y_1-c_2|$ locally in this paragraph only. Formula (12.3) with $S=p^4$ and (12.6) give
$$
 \delta_2(y_2)\gtrsim \frac1{L(1+Ld)} .
$$
If $d\le 1/L$, the ratio in (12.3) is bounded below since $(pL)^{-1}\ge p^{-4}$. The same conclusion up to constants holds on the whole negative side $y_1\le c_2$, since that side has length $O(1/L)$. On the remaining positive side with $d>1/L$,
$$
 0\le c_3-y_2\lesssim \frac1L\log(4/d)
$$
by integrating the **upper** derivative estimate of (12.4). Hence in every case
$$
 \frac{\delta_2(y_2)}{|y_2-c_3|+L^{-2}}\gtrsim \frac1L,
$$
using boundedness of $d\log(4/d)$ for $0<d\le4$. The interval of $y_2$ has length bounded below by a positive constant by (12.4) on the two sides of the second center (the left separation is at least a constant times $1/L$).

Thus the third operation with $m=2\log L=2M$ gives **uniform** disc radii at least a constant times $1/(LM)$ already at the end of its short retreat. Every disc size used here exceeds $p^{-2}$ for sufficiently large $p$ after reducing to the indicated lower bounds. In the last operation the right endpoint has tangent zero, and the left endpoint has negative tangent of magnitude bounded below.

## Choosing the last scale and proving the deadline

Here is a definite rule for $F$, avoiding any unspecified enlargement of a path parameter. Just before the last long retreat let $W=W_3=p^{200}$, with the radius after the wait written $W(1+g_3(r))$ as in part A, in the short-retreat tangent $r$. Take $\delta_*$ to be half the supremum of widths at most $10^{-4}$ on which $g_3$ extends holomorphically to the whole open tube about the real interval with $|g_3|\le p^{-14}$. This number is defined entirely by the exact prefix. By the estimates of part A and the equal-center gluing argument, $\delta_*\gtrsim1/(LM)$. Put
$$
 F=(10^{15}p/\delta_*)^p .
$$
The real interval for $r$ lies in $[-6,0]$ and contains $[-1/2,0]$ for large $p$. Indeed $q^2\le 9m$, and for $q^2\ge D$ the short-retreat calculation gives $D\ge e^{j-1}\ge .3m$. Otherwise $|r|\le1$. At the left endpoint $q^2\ge m$ by inserting $|q|=\sqrt m$ in the formula for $\phi$, and $D\le e^j\le 1.1m$ there.

Use the last run of part A. On the $\delta_*/2$ tube, $x'(r)=(1+r^2)^{-3/2}+o(1)$ has real part at least $.001$ for large $p$. The modulus of $x$ is bounded by 2, its terminal interval has length in $[.3,2]$, and it has a holomorphic inverse on the $10^{-4}\delta_*$ tube by the segment estimate. The final change of tangent axis in [round 10, last run](10b-runs.md) therefore gives $.2\le\sqrt F\,T_m\le3$, and an available tube in $T/T_m$ of width $h_2=10^{-8}\delta_*$. The radius divided by its limiting left-end value $D_e$ satisfies the estimates there with $|b-1|,|\chi|\le p^2/F$ by (10.3).

Take the final straight run and sweep of round 10 with its graph parameter $r_{\rm graph}=10^{-10}\delta_*/p$ in place of $r$. To check the constants, $21p r_{\rm graph}+4\eta<h_2$ for large $p$, $\Lambda^{-1}\le p$ eventually, and
$$
 F r_{\rm graph}^p=10^{5p},\qquad
 4(n+1)\Lambda^n+\frac{4p^2}{F h_2\Lambda}\le p^5/F < \eta ,
$$
where $\Lambda,\eta$ are as in [the landing proof](02a-landing.md), with the new $r_{\rm graph}$. The last strict inequality follows because $\eta=\sqrt{r_{\rm graph}}\,r_{\rm graph}^p/(10^5 p\,10^p)$ and $\delta_*\gtrsim1/(L M)$. Thus the exact real coverage and complex graph estimates apply. The physical path is specified by the first three legs of round 2, the nine runs with waits here, the contact run of duration $pD_e$, and the unique specified iterative sweep of [round 2](02b-sweep.md). It is fixed before choosing a label. The four earlier paragraphs explaining the final scales use $r$ as a bearing tangent only until the new graph parameter is introduced.

All earlier motions have speed at most 1 and the intermediate nonzero ranges do not decrease under any run at speed $V$. After the first capture the only contact used for the actual continuum is the sweep. The final straight approach targets a limiting point, and the arc's right endpoint need not be occupied either. The total time before dilation is bounded by $p^{206}F$ for large $p$, using $D_e\le2WF$ and $\ell\le3p$ in the sweep scale. The factor $p^{206}$ is eventually at most $2^p$. Since $\delta_*^{-1}=O(LM)$, the deadline (12.1) follows by the same speed and length dilation as round 2.

## Tests, rejected shortcuts and ranking

* **Abandoned.** Discarding the short retreat would change the normalized output to approximately $q/\sqrt{1+q^2}$. At $q\asymp\sqrt m$ its derivative has order $m^{-3/2}$, compared with $m^{-1/2}$ in (12.5). This would lose an extra factor of $m$.
* The available width near the untreated mark after the first operation can be only of order $1/(p L)$ in this estimate. The second magnification deliberately uses $S$ much larger than $p L$. No estimate uniform in a continuous change of centers has been assumed.
* **HEURISTIC.** Purely angular adjustments never addressed the power $z^p$ in the last landing. An artificial gap before the first real label, together with a real-variable sweep, would remove the need to extend germs to the left endpoint, but a strong prescribed distortion of the angular interval remains to be constructed.

**HEURISTIC ranking.**

1. A universal superquadratic lower bound, 70%. Unfolding the duplicate departures of round 9 while keeping bounded ranges is the main test. A quadratic construction refutes it.
2. C1, $\log(T/d)=O(P)$, 50%. An approach that distributes the incoming bearings exponentially in a regular coordinate could offset the last root. An unavoidable superexponential time refutes it.
3. C3, a universal cubic lower bound, 40%. A quantitative obstruction must survive increasing budgets. Any subcubic strategy refutes it.
4. C2, $\log(T/d)=\Theta(P)$, 25%. It fails for polynomial growth or a larger necessary logarithmic order.
5. $\log(T/d)\le p\log p+p\log\log p+O(p)$, 80%. A localized change of coordinate near the compressed end might remove $M$. An unavoidable larger remainder refutes it.

**Most important missing lemma.** Obtain lower control on the separation of the two occurrences of the same limiting departure, or exclude a sustained overlap when their separation is exponentially small. The next lower round considers the geometry of late nearly aligned intervals.
