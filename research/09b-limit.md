# Round 9 · Passing the length to the limit

**PROVED, continued from [part A](09-lower.md).** Use the two arcs there. For now the assumption is only a deadline $KP^2$. Times $t$ in the limit are measured in units of $P$. Each statement for either arc is made after a common subsequence.

## Passing to macroscopic fronts

By uniform Lipschitz bounds take uniform limits $H(Pt)/P\to H_0(t)$, $X_P(t,\xi)\to X(t,\xi)$ on $[0,b]$ and both parameter intervals. Put $u_0=H_0'$ a.e. By monotone subsequence selection, $\xi_P(s)\to\xi(s)$ at all continuity points of some nondecreasing $\xi$. We may also take (9.2) and its quiet-window premise to hold eventually for almost every $s$ by summable exceptional measures. Set
$$
 Z(t,s)=X(t,\xi(s)),\qquad r(t,s)=|Z(t,s)|.
$$
At continuity points $s$, $Z(t,s)=0$ for $0\le t\le s$ by the departure threshold and closing. For fixed material parameter the limiting range is nondecreasing. Estimate (9.3) and Fatou give
$$
 |\{s\in[a,t]:r(t,s)<\delta\}|\le 10^6\delta .
$$
Hence for almost every $s$, $r(t,s)>0$ for **all** $s<t\le b$ by using rational times. On that interval
$$
 Z_t=E-u_0,\qquad E=Z/r .
$$
Indeed on compact positive-range intervals the target terms converge uniformly in the integrated equations. For each $t$, variation in $s$ of $Z(t,s)$ and $r(t,s)$ on $[s_1,s_2]$ is at most $K(\xi(s_2)-\xi(s_1))$. Choose right-continuous versions, which does not affect the assertions a.e.

### No loss of the microscopic lower variation on a positive-range interval

For each rational $t\in(a,b]$, including $b$, we prove
$$
 |\partial_s Z(t,s)|\ge2\quad\text{for almost every }s<t . \tag{9.4}
$$
The derivative here is an ordinary almost-everywhere derivative of a map of bounded variation. Simple lower semicontinuity of length would have the wrong direction. This is where the uniform analytic approximation in [round 5](05-lower.md) enters.

Fix continuity points $s_1<s_2<t$ so the entire closed material interval $I=[\xi(s_1),\xi(s_2)]$ has limiting range bounded below by a positive constant at $t$. The corresponding intervals $I_P$ with endpoints $\xi_P(s_i)$ converge and have the same property with a smaller constant. In scaled coordinates their images are within $\epsilon_P=o(h/P)$ of a parametrized analytic curve $B_P(q)$ with a continuous assignment of $q$ and image interval $J_P$. This follows by applying (5.3) to the whole connected interval. If the range floor in units of $P$ is $\sigma>0$, use physical units $2\sigma P$ and fixed budget $K'=\max(1,K/(2\sigma))$, then scale back. Thus the parameter intervals lie in a fixed bounded interval, the tubes have fixed positive width and the holomorphic bounds are uniform. The error after rescaling is exponentially small in $P^{1/6}$.

On $[s_1,s_2]$ choose good $s$ spaced at least $h/P$ apart, in number at least $(s_2-s_1-o(1))P/h$. Use a grid with a translate chosen by averaging the number of good points over one spacing. Their scaled positions at $t$ are mutually separated by at least $(2-o(1))h/P$ by part A. The corresponding $q$ values are distinct, so ordering them on $J_P$ gives
$$
 \mathrm{length}(B_P|_{J_P})\ge 2(s_2-s_1)-o(1).
$$
After a subsequence $J_P\to J$ in endpoints and $B_P$ converges with its first derivatives on a smaller common neighborhood of $J$ by the Cauchy estimates. Thus the limiting curve $B$ has length at least $2(s_2-s_1)$ on $J$.

We need the length with multiplicity. Take any finite partition of $J$ in increasing order. Approximate it by partitions of $J_P$. Because the assignments on $I_P$ are continuous and cover $J_P$, each partition can be realized in order, or in reverse order, along $I_P$ by going between a minimum and a maximum. Pass to a subsequence of the finitely many preimages and use uniform convergence of $X_P$ and the vanishing error. This gives an ordered list in $I$ realizing the partition values under $X(t,\cdot)$, allowing coincidences of list entries only where their values agree. It follows that
$$
 \mathrm{length}(X(t,\cdot)|_I)\ge 2(s_2-s_1).
$$
This argument requires no injectivity of $q$.

Let $A_t$ be accumulated length of $X(t,\cdot)$ from the start of the arc. It is $K$-Lipschitz. The last inequality implies $(A_t\circ\xi)'(s)\ge2$ for almost every $s<t$ by shrinking the interval at continuity points of positive range. Indeed positivity holds throughout a material neighborhood there. At a.e. such point the derivative of $A_t\circ\xi$ equals $|\partial_s Z(t,s)|$. To justify this last step, $A_t'=|X_\xi(t,\cdot)|$ almost everywhere by the length formula. Where $\xi'=0$ both compositions have derivative zero. Where $0<\xi'<\infty$, preimages of a null set have measure zero. For that fact one can split these points into countably many sets on each of which $|\xi(x)-\xi(y)|\ge |x-y|/n$ for $|x-y|<1/n$ with some $n$, by the definition of derivative. Restrict to short subintervals and use the Lipschitz inverse. Apply the chain rule off the exceptional sets. This proves (9.4).

### A fast departure in the limit

For almost every $s$, (9.4) and existence of the derivatives hold at all rational $t>s$. On positive-range compact intervals the derivative $Y(t,s)=\partial_s Z(t,s)$ propagates by the smooth dependence of the flow on its initial position, starting at any such rational time. The limit path is only Lipschitz, which suffices since the absolute target equation has continuous time dependence and smooth spatial dependence away from it. Thus simultaneously for $s<t\le b$,
$$
 2\le |Y|\le K\xi'(s),\qquad Y_t=(I-EE^\top)Y/r .
$$
Let $\chi$ denote the angle of $Y$ with $E$ and use $d\lambda=dt/r$ for this paragraph. Then $d\log|Y|/d\lambda=\sin^2\chi$. The past endpoint has $\lambda=-\infty$ because $r\le2(t-s)$. The integral of $\sin^2\chi$ is finite, and this function is Lipschitz in $\lambda$ because both unit vectors have rates at most 1 in that clock ($E_t=-(I-EE^\top)u_0/r$). Hence $\sin^2\chi\to0$ at the endpoint. Continuity fixes the eventual sign of the cosine. The norm of $Y$ is nondecreasing and bounded below by 2, so
$$
 g(s)=\lim_{t\downarrow s}\partial_s r(t,s)
      =\lim_{t\downarrow s} E\cdot Y,\qquad 2\le |g(s)|\le K\xi'(s).
$$

We record the differentiation along the diagonal carefully. For a.e. $s$,
$$
 \lim_{\ell\downarrow0}\frac{r(s+\ell,s)}{\ell}=-g(s). \tag{9.5}
$$
For fixed $t$ the singular part of the derivative measure in the label time has total variation dominated by $K$ times the singular part of $d\xi$, by the variation estimate above. Its mass on $(s,s+\ell]$ is $o(\ell)$ at a.e. $s$, uniformly in $t$, by differentiation of the fixed finite measure. For the absolutely continuous part use
$$
 F_n(x)=\sup_{x<t\le\min(b,x+1/n)}|\partial_x r(t,x)-g(x)|
$$
on the common full-measure set. This is measurable using rational $t$ and continuity after departure, dominated by $2K\xi'(x)$ and tends to zero a.e. At simultaneous Lebesgue points of these functions and $g$, the mean error made by replacing $\partial_x r(s+\ell,x)$ on $(s,s+\ell)$ by $g(x)$ has limsup at most $F_n(s)$ for each $n$. The boundary value at $x=s+\ell$ from the left is zero by $r(t,x)\le2(t-x)$ at continuity points $x<t$. Integrate the derivative measure up to this left limit, divide by $\ell$, and take $n\to\infty$. This proves (9.5), including when $\xi$ has a singular part.

The quotient on the left lies between 0 and 2. We have proved
$$
 \lim_{\ell\downarrow0}\frac{r(s+\ell,s)}{\ell}=2,\qquad |u_0(s)|=1
 \quad\text{for a.e. }s\in(a,b). \tag{9.6}
$$
Indeed $r_t\le1+|u_0|$ and we use Lebesgue differentiation. Uniform convergence of the scaled paths gives weak $L^2$ convergence of their derivatives $u(P\cdot)$ by integration on intervals and density. Since their norms are bounded by the norm of the limit on $[a,b]$, this is strong $L^2$ convergence there.

The two departures indexed by the **same** typical $s$ give **identical limit positions** at every $t>s$ through $b$. One direct proof uses their distance $D$. From the chord equation of [round 3](03-lower.md) or the normalization identity,
$$
 D'\le \tfrac12(1/r_1+1/r_2)D.
$$
Both ranges are at least $1.5(t-s)$ just after $s$, so going from $s+\epsilon$ to $s+\ell$ costs at most a factor $(\ell/\epsilon)^{2/3}$ for sufficiently small fixed $\ell$. The initial distance is at most $4\epsilon$, proving equality in the limit. Uniqueness propagates equality thereafter. This also holds for any two limiting fast trajectories escaping from the same time.

Continue with [the quantitative separation test](09c-line.md).
