# Round 31B · Counting after a common lower bound on the time

**PROVED.** Work with the limiting time graph of [round 25](25-lower.md), the prices proved in [round 27](27-lower.md), and the hypotheses and notation of [part A](31a-continuation.md). Let
$$
 h=7.26,\quad A_0=1+h,\quad g=8.784,\quad c=.35,\quad
 \theta=200/883,\quad R=1+A_0-c A_0\theta=379919/44150,
$$
$$
 k_*=.84,\qquad W=(1-c\theta)k_*=17073/22075,\qquad F_*=6.1336<F .
$$
The rational tests used here are in [price31.py](certificates/price31.py).

## A shifted graph bound

Consider any subset of actual records of the limiting graph on which $\lambda\ge d_*+x$ for a fixed finite $d_*\ge0$. We may include all its limit points, since this inequality is closed. We claim that if $L'$ is the measure of a set of levels occurring twice on this subset then
$$
 D\ge Wd_*+R L' \tag{31.6}
$$
provided the subset is nonempty. All limits use the aligned **original** observation $t_{\rm obs}$ to define $x$. A joint limiting graph can be obtained by retaining the additional radius $y$ at $t_*$ in the compact record space. Its projection onto $(\lambda,x)$ is the same as before. In particular all price comparisons for fixed lists of the graph persist.

Put $d_0=k_*d_*$. Translate every time by subtracting $d_0$ and adjoin $(0,0)$. In the shifted time variable $i$ each real record satisfies $i\ge x(i)+(1-k_*)d_*$. The rising slope holds including the added point. For a strict decrease $\Delta=x(i)-x(j)>0$ we have
$$
 j-i\ge F_*\Delta,\qquad
 j-i\ge g\Delta-c\big(i+d_0-x(i)\big). \tag{31.7}
$$
In particular the second price still uses the **unshifted** time in the loss. The three-point inequality (25.4) at price $h$ holds for all actual triples, since it uses only time differences. It holds for triples using the added point as well. For the latter with positive drop, put $e=i-x(i)$. Then
$$
 j-x(i)\ge e+F_*\Delta,\qquad
 j-x(i)\ge (1-c)e+g\Delta-cd_0 .
$$
If $e\ge(h-F_*)\Delta$ the first suffices. Otherwise $(1-k_*)d_*\le e<(h-F_*)\Delta$. Use
$$
 (g-h)(1-k_*)>
     (c k_*-(1-c)(1-k_*))(h-F_*),
$$
with the parenthesis positive, to deduce $j-x(i)\ge h\Delta$ from the second. For zero drop use the rising slope.

In particular (25.5) holds as written in shifted times. Its induction uses only the rising slope and the three-point inequality. With the same maximum $M$, last drop $\Delta$, terminal point $z$ and downward covered length $L_J$ for a finite list, the two inequalities preceding (25.6) are now
$$
 \begin{split}
 z&\ge M+A_0(L_J-\Delta)+h\Delta,\\
 z&\ge M+(1-c)A_0(L_J-\Delta)+g\Delta-cd_0 .
 \end{split}
$$
The first is unchanged. The second uses (31.7) **once**, after the prefix bound (25.5). For $\Delta=0$ both follow directly from the prefix inequality at the maximum. Average with weight $\theta$ on the second as before. Since $M\ge L_J$, one gets
$$
 D\ge z+d_0\ge R L_J+(1-c\theta)d_0 .
$$
The nonempty-subset assumption ensures the bound on $z+d_0$ even if the finite list uses only the added point. The downward crossing exhaustion and the countable exceptional values of round 25 now prove (31.6).

## Completing the lower bound

Take the bracketed double levels of measure $L$ in part A. Suppose first $L\le a/G$. Then
$$
 D\ge a+F^2q\ge R L+33q
$$
by (31.3), $G>R$ and $F^2>33$. Otherwise a subset of levels of measure at least $L-a/G>0$ has $x>a/G$. Both occurrences of almost every such level qualify for (31.5). Consequently $d_*<\infty$ and (31.6) yields
$$
 \begin{split}
 D&\ge Wd_*+R(L-a/G)\\
  &\ge R L+(W-R/G)a+W(F^2+F)q\\
  &\ge R L+33q
 \end{split}
$$
by (31.4), $W>R/G$ and $WF_*(1+F_*)>33$.

We can take $q_*$ arbitrarily close to $2(b_0-\alpha-\eta)$, and $q>q_*$. Remove the measure loss and take $\alpha\downarrow0,\ b_0\uparrow b,\ \beta\uparrow B$. This gives
$$
 D\ge2R B+66 b\qquad(b>0).
$$
For $b=0$ the same formula follows immediately from (29.1). Using $E_0=3.35075<E$, $R(E_0-1)<21$ and $B=b+E(1-b)$ gives
$$
 D\ge 2R E_0+24 b>57.66+24 b.
$$
For the unrounded symbolic constant, $E<3.4$ suffices for $R(E-1)<21$. For instance $\pi<22/7$, $\sqrt3>1.73$ give $2\pi/(3\sqrt3)<1.212$. The exponential series through degree ten at $1.212$ plus the tail bound $1.212^{11}/(11!(1-1.212/12))$ is below $3.4$. The upper bound on $\pi$ also follows by subtracting the positive integral $\int_0^1 x^4(1-x)^4/(1+x^2)\,dx$ from $22/7$ by polynomial division. Hence $D\ge2R E$ in all cases. As usual take a sequence of successful paths approaching any finite normalized liminf, extract the subsequences in part A, and use similarity. We have proved
$$
 \boxed{\displaystyle \liminf_{v\uparrow1}(1-v)^2\frac{T(v)}d
   \ \ge\ \frac{379919}{22075}\exp\!\left(\frac{2\pi}{3\sqrt3}\right)>57.66.}
$$
No asymptotic statement here requires that the infimum be attained.
