# Round 4 · Aligning an arbitrary finite jet

**PROVED, continued from [the reduction](04-upper.md).** The speed of the targets in the preparation is one. A control $u(t)$ is Harry's prescribed velocity.

## A local correction by waiting

Suppose finitely many distinct nodes of a regular smooth front are aligned to orders $j_i\ge0$ on one ray. Use the ray as the first coordinate axis and append a wait of any fixed length $B>0$. At each node let $R_i>0$ be the initial range of the wait. They are distinct by noncontraction. All the alignments persist. The map from small transverse controls on the wait to the concatenated angular jets has surjective differential at zero.

Indeed start at a vector $(R,0)$. Vary the control by $(0,\delta h(t))$. The first variation $Y$ in the transverse component satisfies
$$
 Y'=Y/(R+t)-h(t),\qquad Y(0)=0,
 \qquad \partial_\delta\arg r(B)=-\int_0^B h(t)/(R+t)\,dt.
$$
At a node with $j_i\ge1$, the incoming jet agrees with that of the ray parametrized by the incoming range, whose parameter derivative is nonzero. Differentiating in that parameter gives an invertible triangular change of outputs from the derivatives in $R$. At order zero no range derivative is needed. The kernels are therefore, up to nonzero constants and these changes of basis,
$$
 (R_i+t)^{-k},\qquad 1\le k\le j_i+1 .
$$
They are linearly independent by distinct poles, as is seen by clearing denominators and comparing successive highest pole orders. Taking their own finite linear span for $h$ gives an invertible Gram matrix on $[0,B]$. These smooth controls have speed less than one for sufficiently small coefficients. The ordinary implicit function theorem now allows small changes of the incoming jets with exact restoration of all alignments, or arbitrary small changes in the outgoing angular jets. We can use the outgoing jets themselves as parameters. The wait length is fixed, and all other portions of the path can be left fixed. This observation also applies to order zero on either of the two opposite rays with distinct ranges, changing a row sign for the opposite direction.

## Evolution in a moving tangent frame

Choose a reference label with relative vector $R e$, $|e|=1$. Use the clock $dt=R\,ds$ and prescribe controls
$$
 u=(1-a)e-\omega e^\perp,\qquad (1-a)^2+\omega^2\le1,
 \qquad R_s=aR,\qquad (\arg e)_s=\omega .
$$
These equations determine the entire reference motion in advance. Every finite $s$-interval has finite physical time since $0\le a\le2$. Write $w$ for the difference from the reference target to a neighboring target, divided by $R$, in the rotating basis $(e,e^\perp)$. With $J$ rotation by $\pi/2$,
$$
 w_s=\frac{(1,0)+w}{|(1,0)+w|}-(1,0)-a w-\omega Jw.
$$
Choose an oriented unit tangent $t_0=(\cos\psi,\sin\psi)$ in these axes. Differentiating the tangent direction by the linear part of the vector field gives
$$
 \psi_s=\sin\psi\cos\psi-\omega. \tag{4.1}
$$
In the further rotating frame $(t_0,Jt_0)$ write the normalized curve as $y=f(x)=\sum_{j=2}^k B_j x^j+o(x^k)$. The velocity field in that frame has linear matrix
$$
 \begin{pmatrix}
 \sin^2\psi-a & 2\sin\psi\cos\psi\\
 0 & \cos^2\psi-a
 \end{pmatrix}
$$
by conjugating $\operatorname{diag}(0,1)-aI-\omega J$ and subtracting $\psi_s J$. Its nonlinear terms depend smoothly on $\psi$ alone. For the two velocity components $X,Y$ the graph equation is $f_s=Y(x,f)-f_x X(x,f)$. Thus
$$
 (B_j)_s=\big[1-(j+1)\sin^2\psi+(j-1)a\big] B_j+
             P_j(\psi,B_2,\ldots,B_{j-1}). \tag{4.2}
$$
The remaining term is polynomial in the listed lower coefficients with smooth periodic coefficients in $\psi$. Indeed $X,Y$ vanish at the origin. A term of degree at least two involving $B_j$ in the substitution has degree above $j$, as does the product of $f_x$ with the linear off-diagonal term involving $B_j$. These calculations can be done on Taylor polynomials since only finitely many derivatives are used. The tangent frame follows a nonzero derivative, so the graph germs exist at each time regardless of the extent of their domains. Equation (4.2) is triangular and affine in the highest coefficient. In particular two $j$th coefficients with identical lower data have difference multiplied by
$$
 \exp\int [1-(j+1)\sin^2\psi+(j-1)a]\,ds. \tag{4.3}
$$

**Two holds.** With $a=\omega=0$ Harry runs straight along $e$ at speed one. At $\psi=0$ the ray is invariant, and when $B_2=\cdots=B_{j-1}=0$ the highest coefficient is multiplied by $e^s$. At $\psi=\pi/2$ or $-\pi/2$ the coefficient in (4.2) is $-j$. All jets through any fixed order converge to a unique limiting jet for that tangent, recursively obtained by setting the left sides to zero. This follows by solving each scalar linear equation with exponentially decaying kernel, since its forcing tends to a constant. More generally for initial angles in a compact subinterval of $(0,\pi)$ or $(-\pi,0)$, $\cot\psi(s)=e^{-s}\cot\psi(0)$, giving convergence to the respective transverse angle. On compact sets of initial coefficients the whole convergence is uniform. Indeed the scalar coefficient tends uniformly to $-j$, so is eventually $\le-j/2$, and bounded forcing tending uniformly to a limit gives uniform convergence by variation of constants and induction.

## Exact alignment of a single germ through every finite order

We prove by induction on $k$ that any regular germ can be aligned through order $k$ with its **oriented** tangent pointing along the final outward ray when $k\ge1$. Order zero is immediate. For order 1 use $a=1$, $\omega=1$. Equation (4.1) runs around the angle circle at speed at least $1/2$, so one can stop at $\psi=0$.

For $k\ge2$ first attain order $k-1$ by induction. Let $B=B_k$. We construct a maneuver starting and ending at $\psi=0$ with all lower $B_j=0$ which acts on $B$ by
$$
 B\longmapsto \gamma B+D,\qquad 0<\gamma<1 . \tag{4.4}
$$
Controls here can be replayed from any reference range and angle by similarity. Begin with a fixed turn to $\psi=\pi/2$ using (4.1), then hold there as above for time $L$ in the $s$ clock. The lower normalized coefficients converge to a finite limit. On a model germ with these limiting lower data, range 1 and reference angle 0, apply the induction hypothesis through order $k-1$, and append a wait for the local correction proved above. Each finite jet used as a model is realized by a polynomial graph germ. For large $L$ this fixed last maneuver with slightly adjusted controls aligns the actual lower data exactly, preserving the orientation by continuity. To apply it, translate, rotate and scale the model to the post-hold reference. All data and controls here depend only on the lower jet, so (4.3) applies to their action on $B$.

The turn has fixed gain. The hold multiplies differences in $B$ by $e^{-k L}$. The last maneuver has bounded gain as $L$ grows since its time divided by the initial range is fixed, the range never decreases and the integrand of (4.3) is bounded in terms of $k$. Thus a large finite $L$ gives (4.4). If $D=0$, for input $B=0$ the output is fully flat to order $k$. Append a sufficiently short wait, then use the local correction through order $k$ to give a small nonzero angular derivative of order $k$ with all lower outputs unchanged. The output then has $D\ne0$, and the gain is still less than one by continuity and the bound (4.3). The order-$k$ angular derivative is a nonzero multiple of $B_k$ when the lower coefficients vanish. These extra controls are fixed once using the model input zero.

Reflection across the incoming ray conjugates the map by $B\mapsto-B$, because both oriented tangents are outward radial and the upper normal changes sign. We therefore have both affine maps with offsets $\pm |D|$ and the same gain. While $|B|>|D|/\gamma$, take the offset opposite to the sign of $B$. The magnitude decreases by at least $|D|$, so this ends after finitely many steps. If $B=0$ stop. Otherwise a radial hold of length $\log(|D|/(\gamma |B|))\ge0$ makes $|B|=|D|/\gamma$, and one further affine map gives zero. All times are finite, even though no useful uniform estimate in $k$ is given. This completes the induction.

**Referee check.** The argument never asks for a deformation of a jet with infinitely many derivatives fixed. Such an inference would be false for an entire analytic circle at equal speeds. At each induction step the lower coefficients of the trial inputs are identical, so the same controlled path acts affinely on the remaining coefficient. The construction uses only motions of speed at most one. The next step is [simultaneous alignment](04b-joining.md).
