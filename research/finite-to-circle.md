# The finite-to-circle limit

**PROVED using [Round 4](04-upper.md), [G2](../record/tex/sec_G.tex#L90), and the [compactness lemma](../record/tex/main.tex#L222).** Fix $d>0$. Let $T_F(v)$ be the infimum deadline for the directions in $F$, and $T_N(v)=\sup_{|F|\le N}T_F(v)$. The path may depend on $F$. Then
$$
\lim_{v\uparrow1}\lim_{N\to\infty}\frac{T_N(v)}{T(v)}=1,
\qquad
\lim_{N\to\infty}\lim_{v\uparrow1}\frac{T_N(v)}{T(v)}=0.
$$

Indeed for each fixed speed $L=\sup_N T_N(v)\le T(v)<\infty$. Every deadline $B>L$ works for all finite sets separately. On the compact space of paths starting at zero with Lipschitz constant at most one on $[0,B]$, the sets of paths hitting each specified direction are closed. This follows from the stability claim in the compactness lemma. A missed target has strictly positive minimum range on the compact window, so continuous dependence away from zero preserves the miss under sufficiently small uniform path or initial direction perturbations. The closed sets have the finite intersection property. One path therefore catches the entire circle by $B$. Taking $B\downarrow L$ gives $T(v)=L$. This proves the first limit by monotonicity. The same stability shows that catching a dense set by $B$ forces capture of its closure by $B$ on that very path.

For the second limit, the finite bound and G2 give
$$
0\le T_N(v)/T(v)\le C(N)(1-v)/(2v)
$$
for every fixed positive $N$. Thus for every fixed fraction $0<q<1$, the smallest number of directions needed to force at least $qT(v)$ tends to infinity. This argument gives no divergence rate.

**Lean checked subset.** [Deadline.lean](lean/Snitch/Deadline.lean) checks the two fixed-deadline topological implications with compactness and closedness as hypotheses. The pursuit-specific hypotheses and the limit proof above are analytical.
