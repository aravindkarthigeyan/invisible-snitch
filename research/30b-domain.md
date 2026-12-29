# Round 30B · A bounded part of the right half-plane suffices

**PROVED.** Use the hypotheses and notation of [part A](30a-moments.md). For $0<\delta\le1/2$ put $x_0=a\delta^3/32$ and define the compact domain
$$
 \mathcal U_\delta(a,b)=\left\{\frac{x}{1-z}:\
       x_0\le x\le b,\ |z|\le 1-\delta\right\}.
$$
If $f$ is real on the positive part and extends holomorphically to a neighborhood of this domain, with modulus bounded there by $M$, the extension in part A can be taken with
$$
 \boxed{\displaystyle\|i\|_{C^3}\le
 C p^{19}a^{-7}\delta^{-1} e^{3p\delta}M.} \tag{30.4}
$$
In particular $C$ is absolute and uncomputed. The entire domain is contained in
$$
 a\delta^3/64\le|w|\le b/\delta,\qquad
 |\arg w|\le\arcsin(1-\delta).
$$
The angle follows by tangency of a ray through 0 to the disk of radius $1-\delta$ about 1 in the denominator plane. Thus $a^{-1},\delta^{-1}$ polynomial in $p$ and $\delta=o(1)$ allow **subexponential** cost in the input estimate. Taking $\delta=1/p$ costs only a polynomial. In particular no estimate at the origin, nor analytic continuation to unbounded modulus for a fixed $p$, is required.

## The transform and the missing moments

For $k\ge0$, changing variables $X=x/(1-z)$ in the derivative residue for $L(X)=X^{p-1}f(X)$ gives the exact identity
$$
 \frac{L^{(k)}(x)}{k!}
 = x^{p-1-k}[z^k](1-z)^{k-p}
       f\left(\frac{x}{1-z}\right). \tag{30.5}
$$
Indeed $X-x=xz/(1-z)$ and $dX=x\,dz/(1-z)^2$. The coefficient can be estimated on $|z|=1-\delta$ without invoking any extension at $z=1$. For $k=p+j$ with $0\le j\le3$ this gives
$$
 |h^{(j)}(x)|\le C p^j x^{-1-j} e^{2p\delta} M,\qquad x_0\le x\le b,
$$
since $-\log(1-\delta)\le2\delta$ and $(1-\delta)^{-j}\le8$.

Let $P$ have degree less than $p$ with sup norm at most 1 on $[0,a]$. Set $\theta=\delta^2/16$. By the polynomial estimate in (30.3) and Cauchy,
$$
 |P^{(j)}(x_0)|\le j!(a\theta)^{-j}e^{p\delta/2}.
$$
Apply (30.5) with $k=p-1-j$. Its coefficient factor $(1-z)^{-1-j}$ has modulus at most $\delta^{-1-j}$. Thus
$$
 \begin{split}
 |\mathcal B_{x_0}(P)|
 &\le M e^{(5/2)p\delta}\delta^{-1}
    \sum_{j=0}^{p-1}\frac{j!(p-1-j)!}{p!}
              \left(\frac{x_0}{a\theta\delta}\right)^j\\
 &\le \frac{2M e^{(5/2)p\delta}}{p\delta}.
 \end{split}
$$
The ratio inside the power is $1/2$. Use the telescoping identity in part A to transfer from $x_0$ to $a$. The extra absolute value is at most
$$
 M e^{2p\delta}\int_{x_0}^a \frac{dx}{x}
   =M e^{2p\delta}\log(32/\delta^3).
$$
This is where the missing part of the domain is handled. Substitution into (30.1), with $a\le1$, proves (30.4).

## A useful superposition

The construction of $i$ is **linear** in the given graph. Terms of quite different sizes and analytic radii can be treated separately and the results added before one application of the nonlinear sweep. In particular suppose $f=f_1+f_2$ on $[a,b]$, where $f_1$ satisfies the displayed domain condition with size $M_1$, and $f_2$ is holomorphic and bounded by $M_2$ on the union of the disks $|X-x|\le r x$ for $a\le x\le b$, $0<r\le1/2$. Without any continuation past those disks we may add the allowance
$$
 C p^{19} a^{-7} (C/r)^{p+3} M_2 \tag{30.6}
$$
to (30.4) for $\|i\|_{C^3}$. Indeed Cauchy on $|X-x|=rx$ gives
$|L_2^{(k)}(x)|/k!\le(1+r)^{p-1}x^{p-1-k}r^{-k}M_2$.
For the boundary at $a$ use $|P^{(j)}(a)|\le j!(a/4)^{-j}e^p$ from (30.3), and $j!(p-1-j)!/p!\le1/p$. Inserting these bounds into $H,N$ and (30.1) proves (30.6). All constants are uncomputed and independent of the orders, scales and sizes.

This bound makes it possible to correct an error exponentially small in a large **physical time** on a very different chart from the main profile. An application to the original circle follows in [part C](30c-parabola.md).
