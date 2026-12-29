# Round 10 · Angular change, retreat and exact landing

**PROVED, continued from [part A](10-upper.md).** We verify the two pairs of runs. All comparisons are as $p\to\infty$. Absolute constants in $O(\cdot)$ or bounds described as constant multiples are not computed. Each estimate below is used only for fixed exponents of $L=\log p$.

## Aiming at one mark

Take an incoming graph as in part A with interval in $[-2,2]$, $\beta=1/\sqrt n$ or $1/p$, at most two marks, and disc exponent $k$ (3 or 15). The mark $c_*$ to be treated is at distance at least $L^{-6}$ from both ends. When there are two, they are separated by a fixed positive constant. After the wait the radius is $P_0=W(1+g)$, $|g|\le p^{-10}$ in the discs. This follows for run 1 from part A and for run 3 from the retreat estimate below.

In the direction of $c_*$ the incoming signed tangent is $\beta u$ with
$$
 u=\frac{y-c_*}{1+\beta^2 c_* y}.
$$
This map and its inverse have derivatives bounded above and away from zero uniformly in a fixed neighborhood of the interval. Let $q$ be the outgoing signed tangent in this direction. At speed $V$ the change of angle and the output radius $P_1$ satisfy, by (2.2),
$$
 \begin{split}
 B_0(q):=p^{-10}\beta^{-1}q e^{q^2/2}
 &= u e^{E(u)}=:A_0(u),\\
 E(u)&=\frac{\beta^2u^2}{2}+10 L\left(\frac{1+\beta^2u^2}{1+g}-1\right),\\
 P_1 &=P_0\,\frac{1+q^2}{1+\beta^2u^2}.
 \end{split} \tag{10.1}
$$
In particular even at $u=0$ the solution is regular. To derive this, write the magnification in (2.2) as $q/(\beta u)$, exponentiate the time equation, then extend continuously to the axial label.

Write $\Delta=\Delta_A(y)$ at a real center. On discs about the corresponding $u$ of radius $c_2 L^{-k}\Delta$ with small absolute $c_2>0$, inversion of the fractional linear change is valid with room for a disc twice as large. Cauchy's estimate gives $g'=O(p^{-9} L^k)$, so $E,E'=o(1)$ uniformly. Consequently $A_0'=1+o(1)$. On the real axis $B_0$ is strictly increasing, so $q$ increases. The endpoint values of $q$ lie on opposite sides of zero with magnitudes between 1 and $6\sqrt L$: insert the bounds on $\beta$ and the endpoint distances in (10.1). All intervening $q$ are therefore $O(\sqrt L)$.

Let $A'$ be the set of outgoing $q$ values of all marks except $c_*$. For $|\zeta-q|\le 1/L$ we have
$$
 |B_0'(\zeta)|\le C L (|u|+p^{-8}) ,
$$
for an absolute $C$. Indeed the exponential changes by a bounded factor, $|1+\zeta^2|=O(L)$, and at $|q|\ge1$ the exponential with prefactor is bounded by $|A_0(u)|/|q|$. At smaller $q$ use $p^{-10}\beta^{-1}=O(p^{-9})$. The key estimate is
$$
 (|u|+p^{-8})\,\Delta_{A'}(q)\ \le C'\Delta_A(y). \tag{10.2}
$$
Near $c_*$ this follows from $u=O(|y-c_*|)$. Away from the marks the right factor $\Delta_A(y)$ is bounded below. Near the only possible other mark, $|u|$ is bounded below and $|q|\ge1$. There $B_0'(q)=A_0(u)(q+1/q)$ is bounded below in magnitude. Thus $q$ varies by at most a constant times $|y-y_{\rm other}|$ from that mark's image. This proves (10.2).

On the $u$ disc just used, $A_0$ is injective by integrating $A_0'-1$ along segments, and its image contains the disc about $A_0(u)$ of half the input radius by the boundary displacement estimate and Rouché. Thus (10.2) and the bound on $B_0'$ give an analytic inverse $u(q)$ on discs of radius $L^{-k-4}\Delta_{A'}(q)$ about all real centers. The treated mark is gone from the required list. Hence $P_1$ is analytic there with $|P_1|\le W L^2$ for all sufficiently large $p$. If another mark is present its image is at least a constant times $L^{-1/2}$ from both endpoints. Indeed $A_0'$ is bounded below on the real interval, and $B_0'=O(\sqrt L)$ there using $q+1/q$ away from zero and the small prefactor near zero. The original distances in this case are bounded below by part A.

## Returning to a small angular interval

Now take the wait and retreat of run 2 or 4. Reset $W$ to the value in that row, $P_0=W(1+g)$ with $|g|\le p^{-10}$ in the new discs by the previous bound. Put $F_*=p^2$ or $F$, respectively. With the original axis of the preceding approach, the outgoing tangent is $x/\sqrt{F_*}$ and the new radius $P_2$ satisfies
$$
 \begin{split}
 x&=q/\sqrt D,\\
 D&=\frac{1+q^2}{1+g}+\frac{1-q^2(\log F_*+\log D)}{F_*},\\
 P_2&=WF_*+P_0-\frac{P_0 q^2}{1+q^2}(\log F_*+\log D).
 \end{split} \tag{10.3}
$$
Use (2.4) with $s=q^2$ there, replacing $W_0$ there by $F_*D$. The inverse tangent for the opposite direction is handled by a limit at $q=0$.

On the $q$ discs put $a_0=1+q^2$; its real part is $>.9$ for large $p$. The equation for $D$ has a holomorphic solution with
$$
 |D-a_0|\le L^3/p^2 .
$$
On that circle in $D$ the difference of the right side from $a_0$ is $O(Lp^{-10}+L^2/p^2)$ since $\log F_*/F_*\le2L/p^2$ and $|\log D|=O(L)$. Rouché gives a single simple root using the principal branch, with the real solution identified by (2.4). In particular $|P_2-WF_*|\le W L^2(1+\log F_*)$. Cauchy's estimate on half the discs, whose radii are at least $L^{-k-4}/(2p)$, gives
$$
 \frac{dx}{dq}=(1+q^2)^{-3/2}+O(L^{k+9}/p).
$$
For example $|x-q/\sqrt{1+q^2}|=O(L^4/p^2)$ before taking the derivative. Thus the real part of this derivative is at least $L^{-2}$ on the half discs, and the modulus at most 2, since $|q|\le6\sqrt L$ on the real interval. As before use the segment bound and boundary displacement. The inverse exists on discs in $x$ of radius $L^{-k-12}\Delta_{A''}(x)$, where $A''$ is the transported set $A'$. Indeed $\Delta_{A''}(x)\le2\Delta_{A'}(q)$ by the real derivative bound. The real $x$ interval is in $[-2,2]$ and straddles $[-.6,.6]$ for large $p$. The remaining mark, if any, is at distance at least $L^{-6}$ from both endpoints since its incoming distances were at least a constant times $L^{-1/2}$.

This proves the hypotheses for run 3 with $k=15$: the new incoming radius is at most $p^{43}$ in its discs, the angle factor is $1/p$ and the remaining mark is interior. After run 4 there are no marks and $k+12=27$. The physical radius function $P_2$ is then analytic on an entire $L^{-27}$ tube, with the displayed bound relative to $WF$.

## Last run and sweep

At the left endpoint of the $x$ interval, say $x_-$, change the axis to this limiting bearing. The resultant tangent is
$$
 T=F^{-1/2}\frac{x-x_-}{1+x x_-/F},\qquad 0<T<T_m .
$$
By the endpoint bounds we have $1\le\sqrt F\,T_m\le5$. The fractional linear inverse has bounded derivative in the variable $T/T_m$, so $P_2$ is analytic in that variable on the $h_2=L^{-30}$ tube about $[0,1]$. Set $D_e=P_2(0)$, $b(T)=P_2(T)/D_e$, $\chi=1/b-1$. Then
$$
 |b-1|,\ |\chi|\le p^2/F,\qquad
 |\chi(T)/T|\le p^2/(F h_2 T_m)
$$
on this tube after scaling to $T$. The second bound uses $\chi(0)=0$ and the maximum principle as in round 2.

Run along $T=0$ at unit speed for time $pD_e$. Apply the [landing argument of round 2](02a-landing.md) in units of $D_e$, with
$$
 r=\frac1{pL^{32}},\qquad m=\frac{\sqrt r}{100p\,10^p},\qquad
 \eta=\frac{m r^p}{1000},\qquad \Lambda=(T_m/\sqrt n)^{1/p}.
$$
We verify the new estimates since $p\Lambda$ need no longer be small. We have $\Lambda\to0$, $\Lambda^{-1}\le p$ for sufficiently large $p$ and $\Lambda^n=T_m^2/(n\Lambda)\le25/(nF\Lambda)$. In (2.5) on $N_{10r}([0,1+10r])$, $|\theta|\le2\eta$, one has $|z|^n\le2$ and $\sqrt{1+\theta}\,z^p$ stays within $h_2$ of the unit interval by $21pr+4\eta<h_2$. The right side of (2.5) is bounded by
$$
 4(n+1)\Lambda^n+\frac{4p^2}{F h_2\Lambda}
 \ \le\ p^5/F\ <\ \eta
$$
for large $p$, since $F r^p=L^{2p}$. The analytic root construction therefore applies. On the real interval $0<z\le1+2\eta$ we have $0<\Lambda z<1$. This is the needed physical condition, and $\Lambda$ itself tending to zero suffices. All estimates after the root construction in that proof now apply: $|T|^2\le 100/F<\eta$, $|b-1|\le\eta$, horizontal graph scale $\ell=2p\Lambda(1+20\eta)\le3p$, and the normalized graph has norm at most $10\eta$ on $N_{2r}([0,1+r])$. Neither of the surviving endpoints needs to be included, and no real label with $T>0$ is hit during this straight run.

The [round 2 sweep](02b-sweep.md) applies unchanged, since $3pr<1/10$ and its bounds on $m,\eta$ have been kept. Its time is at most $2pD_e\ell$. This gives exact capture for the entire graph by one predetermined path. The earlier four runs and waits cost at most $10p^{80}F$ for large $p$ by the table, $D_e\le2p^{80}F$, and the total including the first three legs, the landing and sweep is at most
$$
 p^{85}F\le(pL^{36})^p
$$
for large $p$. Dilation by $V/v$ and scaling by $d$ give the result.

## Referee checks and live questions

* Every change of angular coordinate above has a verified real inverse. In (10.1) the derivative of the map to the **other** mark is controlled as well, essential for not losing the first gain in the second pair of runs. The retreat on its own does not magnify the bad small interval.
* Landing still composes a general error with $z^p$. A uniform tube in the incoming variable would not remove the remaining $p\log p$ term by this proof. The [residual test](04-upper.md) refutes that generic inference. The possible high-order tangency of the first-stop curve at just one endpoint is insufficient in the argument above.
* All analytic statements are existence results for exact maps. No interpolation of a numerically approximated trajectory enters. The exponential estimates and complex discs are used for a **single** constructed path, and no claim is made for all paths with these first few legs.

**HEURISTIC ranking.**

1. A universal $T/(dP^2)\to\infty$, 70%. The duplicate fast departures from round 9 constrain any quadratic method. A quadratic strategy with delayed unfolding refutes this.
2. C1, $\log(T/d)=O(P)$, 50%. A new method must handle the last high power or avoid it. A proven superexponential obstruction would refute C1.
3. C3, a universal cubic lower bound, 40%. The known compactness arguments need quantitative replacements. A subcubic strategy refutes it.
4. C2, $\log(T/d)=\Theta(P)$, 25%. Both polynomial growth and a superexponential lower bound would refute it.
5. The upper estimate can be reduced to $p\log p+O(p)$ for the logarithm, 65%. A stronger uniformization independently of the last power would do this. A necessary term of larger order than $p$ added to $p\log p$ refutes it.

**Most important missing lemma.** Can two separate material arcs converging to the same fast departure arc be unfolded near a line over a very long interval at bounded range? The next lower round returns to this question.
