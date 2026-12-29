# Source check and scope

The checkout used here is [invisible-snitch, d082494](https://github.com/aravindkarthigeyan/invisible-snitch/tree/d082494a883cee71c78311d1f4412406e8dbf9a3). The reports are published under the research directory. The path is absolutely continuous with speed at most one, equivalently 1-Lipschitz. The target law stops at first contact. All times scale linearly with $d$. Write $p=\lceil 1/(1-v)\rceil$ and $V=1-1/p$. In the tables the bounds are for $T/d$.

## QUOTED baseline

| Range | Lower | Upper | Source |
|---|---|---|---|
| $0<v<1$ | $\max\{G,E\}$ | finite | [G2](../record/tex/sec_G.tex#L90), [E5](../record/tex/main.tex#L603), [Circle.circle_exact_capture](../formal/coq/Circle.v#L142), [Directions.all_directions](../formal/coq/Directions.v#L9) |
| $0<v\le 0.0058$ | same | $13.1$ | [paper/sec1.tex, cor:exact](../paper/sec1.tex#L31), [proof](../paper/sec8.tex#L210) |
| $0<v\le 0.00006$ | same | $10.13$ | [record/tex/sec_T3.tex, cor:Exact2](../record/tex/sec_T3.tex#L813) |

$$
G=\frac{1+2\pi}{1-v}+\frac{2v}{(1-v)^2},
\qquad E=\frac1{1-v}+\frac{2\pi}{(1-v)^{3/2}}.
$$

**PROVED from quoted estimates.** The first small-speed bound rounds up. The upper bound in [paper/sec8.tex, prop:cond](../paper/sec8.tex) with the constants in [paper/sec7b.tex, thm:touchdown](../paper/sec7b.tex) and [paper/appA_tables.tex, tab:core](../paper/appA_tables.tex) yields
$$
U_s(v)=3.77231+\frac{1.2897\cdot7.17768}{1-v} \le 13.083369
$$
on that range. Apply the same uniform-radius compactness argument with the smaller deadline at fixed speed. Below $0.00006$ take the smaller of $U_s$ and $10.13$.

**QUOTED.** [Capture.v, exact_capture](../formal/coq/Capture.v#L29) uses the general smooth-family construction. The order of the quantifiers in Directions.v is one deadline and path before the unknown angle. Contact is equality with strict separation before, and the law is imposed only before contact. [Sharper.v, near_optimal_sweep and every_speed_lip](../formal/coq/Sharper.v#L63) give deadlines for sufficiently small graphs, with size thresholds existential. [Maneuvers.v, finite_landing_capture](../formal/coq/Maneuvers.v#L79) requires a graph landing, with the same limitation. These are consistent with the geometry and analysis guides. The moving graph equations and the straight-run coordinates used below are in [paper/smooth-curves/curves.tex, equations (1), (2), (8)–(10)](../paper/smooth-curves/curves.tex). The two small-speed papers use another construction, a tangential approach and a regularized chase. The readable version states an unspecified small speed.

**QUOTED.** [FiniteLabels.v, finite_labels_deadline and finiteTime](../formal/coq/FiniteLabels.v#L115) give a sufficient deadline $(V/v)pR((2p)^n-1)/(2p-1)$. Equality to the optimal value is not asserted. Already for one label on the radius-$R$ circle the optimum is $R/(1-v)$, achieved by running at it. A bound depending arbitrarily on the number of points cannot give the circle bound by compactness. A *uniform* bound for nested finite sets of dense union does suffice, by [record/tex/main.tex, lem:limit](../record/tex/main.tex#L222). The same compactness argument shows the finite infimum on the circle is attained. Extend paths with deadlines tending to the infimum constantly to a common larger window. Extract a uniformly convergent subsequence. Each fixed label has a further subsequence of hit times converging to at most the infimum. If missed through that time it stays a positive distance away on a slightly larger window, also for the approximants by continuous dependence, a contradiction. The limiting path was chosen before the label.

**QUOTED and corrections.** Lead L2 is already [Corollary E2](../record/tex/main.tex#L567). L3 is the integral of (P0) in that file. L4 is equivalent to the straight flow there and in [paper/sec6.tex, prop:runs](../paper/sec6.tex). The strict bearing order up to and at the first straight stop already appears in [main.tex, prop:order and lem:A1](../record/tex/main.tex#L332). The record predates the general exact-capture theorem. Its open-problem statements about finiteness are obsolete. Also G3(ii) as phrased for “every $t\ge0$” needs $0\le t\le T$, since after $T$ the right side $t+L(t)/(1-v)$ exceeds $T$. We use the valid measure inequality or prove it afresh.

**REFUTED as a general statement.** The claim that a second straight leg catches nothing needs a specified heading and convention about endpoints. After a straight run to the first hit, a second run aimed at the surviving antipode catches it after $2d/(1-v)^2$ additional time. A leg along a missing boundary bearing of the open cone catches no further label. Neither observation counts as a sweep.

**Scope of the check.** I checked the specified Coq sources and both guides at source level, the record including the G proofs, the smooth-curve draft and the theorem statements, construction, estimates and assembly relevant to these results in the circle papers. I have not compiled Coq, reverified its entire dependency tree, or independently audited every regularization estimate or each of the circle paper's 218 checks. The handoff archive is separate from this repository. I treat its statements as leads and record independent arguments where they enter. Status words in headings apply to the mathematical statements and proof steps under them. Probabilities describe research judgments, never evidence in a proof.
