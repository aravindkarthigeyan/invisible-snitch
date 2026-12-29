# Round 28A · A sweep with no shrinking smallness threshold

**PROVED.** There is an absolute $\epsilon>0$, uncomputed, with the following property for every integer $p\ge2$. At target speed $V=1-1/p$, put
$$
 i(x)=\frac{1}{p!}\partial_x^p(x^{p-1} f(x)),\qquad 0\le x\le 2,
$$
where $f\in C^{p+3}([0,2])$, $f(0)=0$. If $\max_{0\le j\le3}\|i^{(j)}\|_\infty\le\epsilon$, one predetermined unit-speed path from zero catches every target on $(x,f(x))$, $0\le x\le1$, by time $2p$.

The smallness is on the **transformed** graph. High derivatives occur in the input transform. The nonlinear evolution after that transform has a uniform bound. This sharpens the sufficient condition of [round 18A](18a-real.md) for smooth data. The proof exhibits two cancellations, one from a fractional linear change of variable and the other from the differences of a sequence of averages.

## 1. The source as two coefficients

Use (18.2) and the same characteristic iteration and reconstruction. On a time slice $a$ write $w=x-a$, $E=w\partial_w$, $\mu=p-1$, $c=h(a,a)$, and suppress the second argument. In particular
$$
 M=C_0,\quad C_p=h,\quad C_{-1}=c,\quad
 E C_j=(j+1)(C_{j+1}-C_j)\quad(0\le j<p),
$$
$$
 F(t,c)=t-\sqrt{1+c^2}\operatorname{arsinh}t,\quad
 B=F_t(M,c),\quad U=-\mu B,\quad
 G=\mu\big(D_a(E F(M,c))-B h_x\big).
$$
Here $D_a=\partial_x^p(w^{p-1}\,\cdot\,)/p!$ and $E F=BQ$ with $Q=E M$. The two inputs of $F$ always refer to the same slice. Its second input is held fixed under spatial differentiation. Set
$$
 d_j=C_j-C_{j-1}\quad(0\le j\le p),\quad D(z)=\sum_{j=0}^p d_j z^j,\qquad
 \mathcal T(A)=(p+1)[z^{p+1}]A-p[z^p]A .
$$
The polynomial $D$ in this proof is different from $D_a$.

We claim
$$
 \boxed{\displaystyle w G=\mu\,\mathcal T\big(F(c+D(z),c)\big).} \tag{28.1}
$$
For $w>0$ use Taylor coefficients in $z$ at zero of the substitution $w\mapsto w/(1-z)$, with $a$ unchanged. Only jets to the orders used are needed. For a function $b$ the substituted series $\widehat b$ satisfies $(1-z)\partial_z\widehat b=\widehat{Eb}$, so
$$
 [z^j]\widehat b=\frac{E(E+1)\cdots(E+j-1)}{j!}b,\qquad j\ge1.
$$
The expression at $j=p$ is $wD_a b$ by the product rule. Consequently $wD_a(Eb)=\mathcal T(\widehat b)$. For $M$ the coefficients are $M$ at zero, $d_j$ for $1\le j\le p$ and $wh_x/(p+1)$ at $p+1$. Indeed $EM=d_1$ and $(E+j)d_j=(j+1)d_{j+1}$ for $1\le j<p$, with $(E+p)d_p=wh_x$. The identities hold on $w>0$ for $C^3$ inputs by the successive average identities, which give the higher derivatives of $M$ there. In $\mathcal T(\widehat{F(M,c)})$ the last coefficient of $\widehat M$ contributes exactly $Bwh_x$. The subtraction in $G$ cancels it, leaving (28.1).

## 2. Uniform estimates on differences

All norms through three derivatives below are maximum norms, with absolute real or complex values. Assume $\|h\|_{C^3}\le m$ on the slice and $0\le w\le2$. We use $m>0$ sufficiently small, independently of $p$. Write $C_j[g]$ when applying the same average to $g(t)$ in $0\le t\le1$, with endpoint values $C_{-1}[g]=g(0)$, $C_p[g]=g(1)$. For interior indices
$$
 C_j[g]=p\binom{p-1}j\int_0^1 t^j(1-t)^{p-1-j}g(t)\,dt \qquad (0\le j<p).
$$
This formula follows by starting at $j=p-1$ and inserting it into the defining average for the previous index. In detail, for the step from $j$ to $j-1$, multiply by $j$ and integrate the scaled function with density $u^{j-1}$, then substitute $t=us$. The kernel integral from $u=t$ to 1 is
$$
 t^j\int_t^1 (u-t)^{p-1-j}u^{-p+j-1}\,du
      =\frac{t^{j-1}(1-t)^{p-j}}{p-j}
$$
by $1-t/u$ as variable. The constants give exactly the preceding average. Alternatively the formula solves $EC_j=(j+1)(C_{j+1}-C_j)$ by integration by parts and the solutions bounded at zero are unique.

Write $C_j^{[p]}$ if the order needs specifying. Integration by parts of $t^j(1-t)^{p-j}$ gives
$$
 C_j^{[p]}[g]-C_{j-1}^{[p]}[g]=\frac{C_j^{[p+1]}[g']}{p+1},\qquad 0\le j\le p. \tag{28.2}
$$
At $j=0,p$ the nonzero boundary terms supply exactly the stated endpoint values. Thus each successive difference taken inside the index range costs another factor at most $1/p$ times one derivative in $t$. Each $C_j$ is an average, either by its definition or by the integral of its nonnegative kernel.

For $0\le q\le3$, $\partial_w^q C_j$ is the average of $t^q h^{(q)}(a+tw)$, including the endpoint convention for $q=0$. With $\Delta$ the forward difference in $j$, (28.2) yields
$$
 |\Delta^r\partial_w^q d_j|\le C m\,p^{-1-r},
 \qquad r+q\le2,\quad 0\le j\le p-r. \tag{28.3}
$$
Indeed the required derivatives in $t$ have order $r+1\le3-q$ and $w\le2$. For the third derivative write
$$
 \partial_w^3 d_j=X_j-X_{j-1},\qquad
 |X_j|\le m,\quad X_{-1}=0,\quad |X_0|\le m/(p+1). \tag{28.4}
$$
Here $X_j=C_j[t^3 h'''(a+tw)]$ and $C_0[t]=1/(p+1)$. Only this endpoint needs extra smallness.

## 3. The coefficient estimate

We prove a multilinear bound to keep track of the endpoint $w=0$. For each of $k\ge2$ factors let $D_i$ denote the polynomial formed by the same difference rule from $h_i$, with $\|h_i\|_{C^3}\le m_i$ on the required slice. Then
$$
 \left|\partial_w^q\mathcal T\left(\prod_{i=1}^k D_i\right)\right|
       \le \frac{C^k}p\prod_i m_i\qquad(0\le q\le3). \tag{28.5}
$$
The constant is independent of $p,k$. Here and in the proof, values with index $p+1$ refer to coefficients in the ordinary product, with each factor truncated at degree $p$.

For a sequence $b$ on $0,\ldots,p$ say it has bounds of order $l\in\{0,1,2\}$ with constant $B_*$ when $|\Delta^r b_j|\le B_*/p^{1+r}$ through $r=l$ for indices within this range. Truncated convolution through index $p$ preserves any common order with constant at most $6$ times the product of the constants. For order zero sum at most $p+1$ terms. For the first difference use
$$
 \Delta(b*d)_j=b_{j+1}d_0+\sum_{i=0}^j b_i\Delta d_{j-i}.
$$
For the second, difference once more to get the two terms $\Delta b_{j+1}d_0+b_{j+1}\Delta d_0$ and the sum with $\Delta^2d$. This proves the assertion. Coefficients up to $p+1$ of the full product are also bounded at order zero by iterating the same counting estimate with $p+2$ terms.

Expand the $q$ derivatives by assigning each of the at most three differentiations to a factor. The number of terms is at most $k^3$. If each factor receives at most two differentiations, all have order zero and at least one factor has order one, by (28.3). Call this factor $d$, and let $b$ be the product of the rest. Then
$$
 (b*d)_{p+1}-(b*d)_p=b_{p+1} d_0-b_0 d_p+\sum_{i=1}^p b_i(d_{p+1-i}-d_{p-i}).
$$
This is bounded by $C^k\prod_i m_i/p^2$. Since $\mathcal T$ gives the last coefficient plus $p$ times this difference, (28.5) follows for these terms.

Suppose finally that a single factor has received all three differentiations. Call it the first factor. The product $b$ of the other factors has bounds of order two with $B_*=C^k\prod_{i=2}^k m_i$, also bounding $p|b_{p+1}|$. Write
$$
 L_j=(p+1)b_{j+1}-p b_j.
$$
Then $|L_p|\le 3B_*$, $|L_j|\le2B_*/p$ for $j<p$, and $|\Delta L_j|\le2B_*/p^2$ for $j<p-1$. By (28.4) the contribution is exactly
$$
 L_p X_0+\sum_{j=1}^p L_{p-j}(X_j-X_{j-1}).
$$
The first term has bound $3B_* m_1/p$. Summation by parts bounds the sum by $6B_*m_1/p$, using the two endpoint weights and at most $p-1$ successive weight differences. This proves (28.5) even for the top derivative. Replacing these averages by independent bounded variables earlier in the calculation would lose this cancellation.

There is a useful strengthening for every factor in (28.5). We may replace $m_i$ by a bound on derivatives **one through three** alone, after increasing the absolute constant, since $D_i$ is unchanged under subtraction of $h_i(a)$ and the slice length is at most 2.


## 4. Division by the gap

Taylor expansion at $c$ gives
$$
 F(c+z,c)=F(c,c)+\sum_{k\ge2} a_k(c) z^k,\qquad
 |a_2(c)|\le C m,\qquad |a_k(c)|\le C^k\quad(k\ge3)
$$
for $|c|\le m$ small, by $F_t(c,c)=0$, $F_{tt}(c,c)=c/(1+c^2)$ and analyticity on a fixed disc. The sum of the absolute coefficients of $D$ is at most $Cm$ by (28.3). Thus the series represents the composition in (28.1). The constant has zero transform, and (28.5) gives $\|R\|_{C^3}\le C m^3$ for $R=wG$ before division. Uniform convergence of the differentiated series follows from (28.5) and $m$ sufficiently small. The bounds on this slice depend only on the inputs on $[a,a+w]$ at each evaluation point, including one-sided derivatives. They are valid also for complex-valued inputs of sufficiently small norm.

We need a full three derivatives on **$G$** after division. For $w>0$ fix the spatial scale $w$ temporarily, set $H(t)=h(a+wt)$ and let $P(t)$ be its Taylor polynomial of degree two at zero on $0\le t\le1$. Subtracting their common value $c$,
$$
 \|H-c\|_{C^3}+\|P-c\|_{C^3}\le Cmw,\qquad
 \|H-P\|_{C^3}\le C m w^3.
$$
These follow by Taylor's formula with bounded third derivative. Apply (28.5) in the variable $t$ on $[0,1]$ to the difference of the two series for $R$, using the same $c$. Telescope each product, with one factor from $H-P$ and all other factors from $H-c$ or $P-c$. Since $\mu\le p$, this gives, for $0\le q\le3$,
$$
 |\partial_w^q(R_h(w)-R_{\rm poly}(w))|\le C m^3 w^{4-q}. \tag{28.6}
$$
Here the polynomial in the original variable is $h(a)+h'(a)w+h''(a)w^2/2$, and $R_{\rm poly}$ uses this fixed polynomial. To check scaling, for fixed scale $w$ each average of $H$ evaluated at $t$ is the original average at gap $wt$. Thus the $q$ derivatives in $t$ at 1 are $w^q$ times the required derivatives. The two factors in the quadratic term give $w^3 w$, and higher powers cost only absolute factors since $w\le2$.

For the polynomial itself, $R_{\rm poly}$ is holomorphic on $|w|<4$ with modulus at most $Cm^3$ by applying the value part of (28.5) to the complex polynomial on each rescaled interval $0\le t\le1$. It vanishes at zero. Cauchy estimates or the maximum principle give $\|R_{\rm poly}/w\|_{C^3([0,2])}\le C m^3$. For the difference apply Leibniz to (28.6) divided by $w$, giving bounds $C m^3 w^{3-q}$ for $q\le3$. For each fixed $p$ continuity of the third derivative also holds at zero. Indeed the map from the finite set of averages to $R$ in (28.1) is analytic near constant inputs. Its expansion in the differences starts at degree two. For $C^3$ averages vanishing at zero, products of at least two of them divided by $w$ have continuous derivatives through order three. To see this last assertion subtract the degree-three Taylor polynomial of each factor. Its remainder has derivatives $o(w^{3-q})$ for $q\le3$, and a second vanishing factor has derivatives $O(w^{1-q})$. The product divided by $w$ with at least one remainder then has derivatives $o(w^{3-q})$. One can factor the analytic function as a finite sum of products of two differences with analytic coefficients by the integral Taylor formula. This proves the assertion, also for a continuous family with jointly continuous spatial jets. This continuity step uses no uniform constant in $p$.

Finally $M-c=C_0[h(a+tw)-c]$ is bounded by $mw/(p+1)$ and its first three derivatives are bounded by $m/(p+1)$ since $C_0[t^q]\le C_0[t]$ for $q\ge1$. Use $F_t(c,c)=0$ and the bounds on the next derivatives. We have proved
$$
 \boxed{\displaystyle
   \|G\|_{C^3}\le C m^3,\qquad
   \|U\|_{C^3}\le C m^2,\qquad G(a,a)=U(a,a)=0 .} \tag{28.7}
$$
All constants are independent of $p$.

## 5. Exact sweep

Take $0\le a\le1.1$ and $a\le x\le 2-a/3$. Choose an absolute $m>0$ so small that all estimates above hold and both right sides in (28.7) are at most $.001 m$ for the first and $.001$ for the second. Take $m\le .01$ and $\epsilon=m/2$. Start at $h^0(x,a)=i(x)$ and use successive characteristic solutions
$$
 (\partial_a+U(h^j)\partial_x)h^{j+1}=G(h^j),\qquad
 h^{j+1}(x,0)=i(x).
$$
All backward characteristics stay in the domain, since $|U|\le .001$ and the boundaries move with speeds 1 and $-1/3$. The derivatives in (28.7) are spatial. If all spatial derivatives through order three of $h^j$ are continuous and bounded by $m$, the characteristic formula has the same continuous spatial derivatives for $h^{j+1}$ by differentiating the flow. On boundary points one may use one-sided limits of the variational equations along the characteristics. To bound the derivatives of order $q\le3$ along a characteristic use the source
$$
 \partial_x^q G -\sum_{j'=1}^q\binom q{j'}(\partial_x^{j'} U)
                                      \partial_x^{q+1-j'} h^{j+1}.
$$
This formula follows also from three derivatives of the characteristic integral, so no fourth derivative of the new field is needed. The maximum through order three is at most
$(m/2+1.1\cdot .001m)\exp(1.1\cdot .007)<m$
by Gronwall. This proves the uniform bound on all iterates.

For convergence at fixed $p$, $U,G$ are Lipschitz in the sup distance of two such inputs, with a finite constant permitted to depend on $p$. Indeed $R$ in (28.1) depends smoothly on finitely many bounded averages, and vanishes to second order in their differences. The averages contract the sup distance and every difference is $O(mw)$. Thus the difference of the numerators is at most $C_p w\|h-\tilde h\|_\infty$, enough for division. The sup difference of successive iterates is therefore bounded by $C_p$ times the time integral of the preceding difference, by the characteristic comparison of round 18A. The exponential series gives uniform convergence. The same integral formulas between two slices give a uniform joint Lipschitz estimate by the spatial derivative bounds and the displacement of the characteristics. The limit satisfies the characteristic integral equation, hence the transport equation a.e.

For completeness, the reconstruction in [round 18A](18a-real.md) applies with only such Lipschitz regularity. In (28.1) the expansion through $p+1$ on a fixed slice at $w>0$ uses $h_x$ only in the term canceled by transport, which holds at points of differentiability. Equivalently the continuous formula agrees with (18.2) by approximating a fixed Lipschitz slice uniformly by smooth functions with uniformly bounded Lipschitz constants, using the derivative-free expressions away from the diagonal. Thus $h_a=\mu D_a(BQ)$ a.e. Integrate with $w^p M=p\int_a^x(x-t)^{p-1}h(t,a)\,dt$ as there to obtain
$$
 g(a)=p\int_0^a h(t,t)\,dt,\qquad f_{\rm moving}=g+w M,\qquad
 (f_{\rm moving})_a=\mu(M+BQ).
$$
The initial graph is $f$ by inversion, as $f(0)=0$. The displayed derivative holds at every interior point by the continuous right side and integration. Along $x'=U$, the position $(x+\mu a,f_{\rm moving})$ has vector $w(1,M)$ relative to Harry at $(pa,g(a))$, and velocity $\mu(1-B)(1,M)$ in this clock. With physical time derivative $dt/da=p\sqrt{1+h(a,a)^2}$ these are precisely unit speed for Harry and outward speed $V$ for the target. Starting at $0<x\le1$ the right boundary cannot be reached, and the positive gap decreases at rate at least $.999$ until it vanishes continuously by $a=1.1$. The label $x=0$ is already caught. This gives exact first hits by time $2p$, with a fixed path. Uniformity of the iteration count or the convergence rate in $p$ is unnecessary.
