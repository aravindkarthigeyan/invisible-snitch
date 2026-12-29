# Round 1 · A stronger winding bound and the slow-target derivative

The baseline is [here](00-baseline.md). Write $G,E,U_s$ as there. Units in the table are $T/d$.

| Range | Best lower after this round | Best upper after this round | Status |
|---|---|---|---|
| $0<v<1$ | $\max\{G,E,W\}$ | finite | PROVED $W$ below, others QUOTED |
| $0<v\le0.0058$ | same | $U_s(v)$, also $10.13$ if $v\le0.00006$ | PROVED from QUOTED estimates |
| $v\downarrow0$ | $\liminf (T/d-1-2\pi)/v\ge 3+4\pi+4G_{\rm Cat}$ | as above | PROVED lower |
| $v=1/2$ | $W\simeq23.3671$ | finite | NUMERICAL evaluation, PROVED formula |

## HEURISTIC selection before the proof

1. Improve L1 at every speed by keeping the exponential factor inside Cauchy–Schwarz (80%). The lost factor is at least one. A configuration with bearing variation concentrated where the tangent is almost radial could defeat uniform gain. This would improve fixed speeds.
2. Force the first-order cost of stretching along the stationary optimum as $v\downarrow0$ (75%). Near-minimal paths should converge to one radial leg and a full lap. A different equal-length tour or failure to control first hits in the limit would kill the argument. This targets a slope near 19.
3. Strengthen pre-contact perimeter growth to $4v$ (40%). A straight start suggests this rate. A curved prefix with smaller time-averaged growth refutes it. It would double the leading coefficient of G2.
4. Prove C3 through one unavoidable long, narrow run (15% for this method). A long run after a cut can put some labels very far away. A path with frequent gradual turns evades the proposed reduction. A proof would gain a full power.

**Tests.** A straight run and a wait both satisfy the winding premise until contact. A full lap at positive speed need not catch a moving circle. No winding estimate here transfers to two or three labels. Neither a finite sample nor an assumed continuous catch order is used. At speeds close to one the L1 mechanism alone loses to G2. I selected the first two conjectures because both can be decided directly. The fourth lacks a general run-extraction argument.

## PROVED · General accounting

Use $d=1$ until the last rescaling. For a label $\alpha$ let $r=S-H$, $\rho=|r|$, $e=r/\rho$, $u=H'$, and $\tau$ its first hit. The vector field is continuous and locally smooth in position off contact, and the solution up to any finite contact is Lipschitz since $|S'|=v$. Thus $\rho'=v-u\cdot e$ a.e. before contact. Integration to contact gives
$$
 (1-v)\tau=1+\int_0^\tau(1-u\cdot e)\,dt,\qquad
 \rho(t)\le(1-v)(\tau-t).
$$
With general $d$ the 1 outside the integral becomes $d$. This proves L3 with the following quantifier detail. Take the supremum of the integrals for each path whose completion time is the supremum of the hit times. A cubic lower bound implies existence of a label with integral at least $c'd/(1-v)^2$ for any smaller positive constant $c'$ than the lower coefficient, sufficiently near one. A supremum need not be a maximum. The converse follows directly.

For two surviving labels the derivative of half their squared distance is
$v(\rho_1+\rho_2)(1-e_1\cdot e_2)\ge0$. Taking the limit at the earlier contact proves L2, even starting from any common earlier time. In particular every label has a different hit time.

Let $w=S_\alpha$ denote the derivative **in the label** in this report, $l=|w|$. Smooth dependence on compact subintervals off contact yields
$$
 w_t=\frac v\rho(I-ee^\top)w,\qquad
 l_t=\frac{v l}{\rho}\sin^2\chi,\qquad
 \chi=\arccos(|w\cdot e|/l)\in[0,\pi/2].
$$
Thus $l\ge1$. Put $m(\alpha)=\lim_{t\uparrow\tau}l(t)$. If all labels are caught by $T$, then
$$
 Z=(1-v)T-1\ \ge\ \int_0^{2\pi}m(\alpha)\,d\alpha. \tag{1}
$$
Here is an independent proof of this input from record G3. The survivor set at any time is open by compact-interval continuous dependence up to that time, so $\tau$ is Borel. On labels hit in a time bin $(a,b]$ the map from their times to their positions at $a$ is $(1-v)$-Lipschitz by L2 restarted at $a$. Their image has length at most $(1-v)(b-a)$ by the Lipschitz property of Hausdorff outer measure. By the arclength formula for injective regular curves on the open survivor set, this length is the integral of $l(\alpha,a)$ over the labels in the bin. The formula holds on Borel subsets by local parametrization by arclength and countable subdivision. Subdivide $[1/(1-v),T]$ dyadically, summing over bins. An initial hit at the leftmost endpoint affects at most one label. Left endpoints increase to the hit from below. Monotone convergence proves (1). This argument allows infinite stretch on a null set.

## PROVED · An improvement of L1

Define
$$
 C(x)=\int_0^x \frac{v\sin^2 y}{1-v\sin y\cos y}\,dy,\quad
 C_* = C(\pi/2)=\frac{v(\pi/2+\arcsin(v/2))}{\sqrt{4-v^2}} .
$$
Indeed reflection exchanges sine and cosine in the numerator. Averaging and putting $t=\tan y$ gives $(v/2)\int_0^\infty dt/(1-vt+t^2)$, with the value above. Put
$$
 F(\beta)=\sqrt{1-|\sin\beta|},\qquad
 k=\int_0^{2\pi}F=8(\sqrt2-1),\qquad j=\int_0^{2\pi}\sqrt F.
$$
For $k$ integrate $\cos(\beta/2)-\sin(\beta/2)$ on the first quadrant and multiply by four. Define
$$
 A=4\pi^2 e^{2C_*}+\frac{vk^2}{1-v},\qquad
 B=\frac{2v^2 k j^2}{3(1-v)},\quad
 z>0,\quad z^2=A+B/z,\qquad W=\frac{1+z}{1-v}.
$$
The root is unique since $z^2-B/z$ increases from negative infinity to positive infinity. **Then $T\ge W$.** The term $B/z$ makes this strictly stronger than L1 at every positive speed.

**Proof.** Set $M=l e^{C(\chi)}$, $s=\sin\chi$, $g=1-v\sin\chi\cos\chi$. With $\psi$ the angle of $w$ relative to $e$, a local lift gives
$\rho\psi'=v\sin\psi\cos\psi+u\cdot e^\perp$
by the vector equations above. Folding modulo $\pi$ to the acute angle,
$\rho\chi'\ge v\sin\chi\cos\chi-|u\cdot e^\perp|$ a.e. At a differentiability point at a fold extremum the derivative vanishes, which also gives this inequality. The folded angle is locally Lipschitz by the lift. Consequently
$$
 M_t\ \ge\ \frac{v l s^2}{\rho}\frac{e^{C(\chi)}}g
             (1-|u\cdot e^\perp|)\ge0 . \tag{2}
$$
If $m$ is finite, $M$ is bounded and increasing so $C(\chi)$ has a limit. It must be zero, since otherwise $\int^ \tau v s^2\,dt/\rho=\infty$ by the closing bound, contrary to bounded $\log l$. Hence $M\le m$ also in this case.

For $t<1/(1-v)$ write $b=1-(1-v)t>0$, $\Phi=\int M\,d\alpha\le Z$. Everything is uniformly locally Lipschitz in time on compact subintervals by positive separation, so differentiation under the integral is justified a.e. by Fubini and absolute continuity. A lift $\beta$ of the bearing gains $2\pi$ around the labels by homotopy from time zero. Thus $|d\beta|=(ls/\rho)d\alpha$ and for any continuous nonnegative periodic weight its integral against $|d\beta|$ dominates the integral over one period, by the chain rule for a primitive. Shift $F$ to the instantaneous heading of $u$, arbitrary for $u=0$, so $1-|u\cdot e^\perp|\ge F(\beta)^2$.
By (2) and Cauchy–Schwarz,
$$
 \sqrt{\Phi\Phi'/v}\ \ge\
 \int\sqrt\rho\,F(\beta)\frac{e^{C(\chi)}}{\sqrt g}\,|d\beta| .
$$
The key retained factor satisfies
$$
 C(\chi)-\tfrac12\log g
 \ge \tfrac v2(\chi-\sin\chi\cos\chi)+\tfrac v2\sin\chi\cos\chi
 \ge vs/2 .
$$
Therefore $e^{C(\chi)}/\sqrt g\ge1+vs/2$. Also
$$
 j^2\le\left(\int \sqrt F\,|d\beta|\right)^2
 \le\left(\int Fs\,|d\beta|\right)\left(\int l\,d\alpha/\rho\right)
 \le\left(\int Fs\,|d\beta|\right)Z/b .
$$
The middle inequality follows by writing both factors in $\alpha$, and is valid at $s=0$. We get
$$
 (\Phi^2)'\ge 2vb\left(k+\frac{vj^2 b}{2Z}\right)^2
 \ge 2vb k^2+\frac{2v^2 k j^2 b^2}{Z}.
$$
Integrate to the first possible hit by a left limit. Since $\Phi(0)=2\pi e^{C_*}$ and $\int b^q\,dt=1/((q+1)(1-v))$ for $q=1,2$, this gives $Z^2\ge A+B/Z$ as claimed. Omitting the retained gain gives L1 directly. The handoff crossover with G2 near $0.85636$ and the new crossover near $0.86151$ are NUMERICAL comparisons only.
