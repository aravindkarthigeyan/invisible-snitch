# Round 18C · Complex continuation of the averaged passage

**PROVED.** Continue [part B](18b-averaging.md) with
$$
 L=\log p,\quad h=1/(pL^2),\quad \epsilon=h^{1/3},\quad
 m=\epsilon^{-1}L^{-2},\quad \Delta=L^{-2},\qquad \mu_0 m=p .
$$
In particular $\epsilon^2m^2=L^{-4}$. Constants in estimates are absolute and not computed. Run (18.5) for slow time $S_*=(4+4/\alpha)m$. Thus $D/D_0=\exp((4+4/\alpha)p)$. A positive radius never falls to zero during this motion.

## Preparing the inputs

Use the first three legs of [round 2](02-upper.md) and the first two operations of [round 12](12b-scales.md). These yield a bearing tangent $y_2/p$ on $I=[y_-,y_+]\subset[-2,2]$, of length bounded below by a positive constant. Endpoints can be limiting. The incoming radius has modulus $\le p^{140}$ on the $c\Delta$ tube by round 12. Wait for $W/V$ with $W=p^{200}$ and follow the bearing $y_2=0$ at speed $V$ for $W\log(p/m)/V$. The calculation at the beginning of [round 14B](14b-physical.md) gives the angle
$$
 2y_2/m+O(m^{-3})
$$
and radius bounded by $2W$ throughout that tube. Indeed the exponential error in the formula there is $O(L/p^2)$ since the old radius divided by $W$ is $O(p^{-60})$. Use a final wait $D_0/V$ with $D_0=p^{240}$. Choose the reference axes in (18.5) so the physical incoming bearing relative to Harry is $A+q/m+O(m^{-3})$ with $q=2+2(y_2-y_-)\in[2,10]$. Use the full real $q$ interval $I_q$ traced this way. In $(S-O)/D_0$ the difference from this relative position divided by $D_0$ is $b(0)e_1=O(\epsilon^2)$. Taking the polar coordinates locally and applying the inverse of the change in (18.8) therefore gives, on a $c\Delta$ tube about $I_q$,
$$
 x_0=A+q/m+O(m^{-3}+\epsilon^2),\qquad Y_0=O(\epsilon^2). \tag{18.11}
$$
The local polar charts use the lift with the stated real angle and agree by uniqueness.

## An analytic function representing the autonomous output

First suppress $\mathcal E$ in (18.8), keeping the exact initial data (18.11). The autonomous system is
$$
 \dot x=\mathcal F(x,Y),\qquad
 \dot Y=-\mu_0Y+\mathcal G(x,Y). \tag{18.12}
$$
All fixed derivatives of the two script letters are uniformly bounded in smaller fixed complex domains. We will analytically continue its **output map**. The real-time solution need not stay in the same complex charts at every intermediate time for all the complex inputs.

Fix a small constant $d_1>0$ and stop first at $x=A+d_1$. Take $u=x-A$ as the independent variable and follow the straight segment from $u_0=x_0-A$ to $d_1$. On this segment $|\arg u|=o(1)$ uniformly, the tangent direction has small argument, and $|u|\gtrsim m^{-1}$. As long as $|Y|\le C_2\epsilon^2$,
$$
 \mathcal F(A+u,Y)=\alpha u^2(1+O(|u|)+O(C_2\epsilon^2/|u|^2)).
$$
Parametrize the segment by length $\ell$ and put $k=(du/d\ell)/\mathcal F$. For $d_1$ small and $p$ sufficiently large, $\operatorname{Re}k\ge |k|/2$. Thus
$$
 \frac{dY}{d\ell}=k(-\mu_0 Y+\mathcal G).
$$
At $|Y|=C_2\epsilon^2$, the derivative of $|Y|$ is strictly negative for $C_2$ larger than twice the bound on $|\mathcal G|$ and larger than the initial constant. This closes the bound and gives existence throughout. Using the affine parameter from 0 to 1 instead of length in the defining ODE gives holomorphic dependence on $q$. This follows by local analytic Picard iteration along each compact segment. The elapsed complex time is
$$
 t_1(q)=\int_{u_0}^{d_1}\frac{du}{\mathcal F(A+u,Y(u))}
       =\frac m{\alpha q}+O(\log m+\epsilon^2 m^3).
$$
Indeed the integrand error compared with $1/(\alpha u^2)$ is bounded by $C(1/|u|+\epsilon^2/|u|^4)$, and the starting-point substitution costs $O(m^{-1}+\epsilon^2m^2)$.

Continue in $x$ to $B-d_2$ with a fixed sufficiently small $d_2>0$. On this compact middle segment $\mathcal F(x,0)$ has a positive lower bound depending on $d_1,d_2$ only. The same bound on $Y$ holds and the added time is $O(1)$. Write $t_2$ for the total time so far. The remaining complex time
$$
 T_q=S_*-t_2(q)
$$
has real part at least $m$, modulus $O(m)$ and argument tending uniformly to zero.

There is an equilibrium $(x_e,Y_e)=(B,0)+O(\epsilon^2)$ of (18.12). Solve $Y=\epsilon^2\mathcal G(x,Y)$ by contraction and then use the simple angular zero near $B$. The two eigenvalues there are real, $-\kappa$ and $-\lambda$ with $c<\kappa<C$, $\lambda=\mu_0+O(1)$, since the matrix has bounded off-diagonal entries, first diagonal entry negative bounded away from 0 and second diagonal entry $-\mu_0+O(1)$. Eigenvectors can be normalized to give a change of basis $I+O(\epsilon^2)$. Use coordinates $(z_1,z_2)$ of displacement from the equilibrium in this basis. The nonlinear remainder is $O(|z|^2)$ in a fixed disc, uniformly, as the large part is linear.

At $B-d_2$ we have $z_1=-d_2+O(\epsilon^2)$, $z_2=O(\epsilon^2)$. Solve up to $T_q$ along the segment from 0. Variation of constants gives
$$
 |z(t)|\le 3 d_2 e^{-\kappa\operatorname{Re}t},\qquad
 e^{\kappa T_q}z_1(T_q)=-d_2+O(\epsilon^2+d_2^2),\qquad
 e^{\kappa\operatorname{Re}T_q}|z_2(T_q)|=O(\epsilon^2+d_2^2).
$$
For the first estimate bootstrap the displayed bound, multiply the integral terms by $e^{\kappa\operatorname{Re}t}$ and use $\int_0^t e^{-\kappa\operatorname{Re}u}|du|\le2/\kappa$ along the segment. Take $d_2$ small first. The same estimates give the component bounds. These solutions again depend holomorphically on $q$ by using the affine segment parameter. On real inputs all three pieces agree with the actual autonomous flow in real time by uniqueness and the positive angular speed in the first two pieces.

Return to physical variables at the fixed final phase $\eta=S_*/h$ using $\Psi$ and the translation by $-b(\eta)e_1$ in the rotating frame. Let $\theta_e$ be the physical bearing, from Harry, of the transformed equilibrium at this phase. Measure half-angle tangent $u$ **toward decreasing angles from $\theta_e$**. The linear functional for this tangent at the equilibrium is $(-1/2,0)+O(\epsilon)$ in displacement coordinates, by the near-identity changes and the small translation. Hence the autonomous output in these coordinates has
$$
 u_0^{\,\mathrm{out}}(q)=e^{-\kappa T_q}(d_2/2+O(d_2^2+\epsilon d_2+\epsilon^2)).
$$
Use $d_2$ fixed small enough and the branch of the logarithm real on the real interval. With $\ell_0(q)=\log u_0^{\,\mathrm{out}}(q)$ this proves
$$
 \frac{\ell_0(q)}m=-\kappa(4+4/\alpha-1/(\alpha q))
       +O(L^{-4}+(\log m)/m). \tag{18.13}
$$
The error is uniform on a $c\Delta$ tube of the whole interval. The normalized physical range $R_0(q)$ in units of $D(S_*)=D_0 e^{\mu_0S_*}$ is holomorphic and bounded by 2 there, and near 1. By Cauchy on a half tube the derivative error in (18.13) is $o(1)$ since $\Delta=L^{-2}$. Thus the real part of $\ell_0'/m$ is negative bounded away from zero there, and its modulus is bounded. Also $\operatorname{Re}\ell_0\le-c m$ and $|\ell_0|\le C m$.

## Exact output and the narrow complex neighborhoods

**PROVED.** There is a fixed integer $J>0$ such that the actual logarithm and range $\ell,R$ are holomorphic on the $p^{-J}$ tube of $I_q$ with
$$
 |\ell-\ell_0|+|R-R_0|\le e^{-c p L^{3/2}} . \tag{18.14}
$$
Here and later $c$ is allowed to decrease by a fixed positive factor.

For details, center at a real input and its real autonomous solution. As long as another solution remains within $p^{-2}$ in state, measure the difference by $D_*=|\delta x|+(C_3/\mu_0)|\delta Y|$ with a sufficiently large fixed $C_3$. By the mean-value formula along segments in the state variables, its upper right derivative satisfies
$$
 D_*'\le \big((\mathcal F_x^{\rm ref})_+ + C p^{-2}+C/\mu_0\big)D_*+
 C e^{-c p L^{3/2}} .
$$
Here the angular logarithmic rate uses the real reference derivative plus $O(p^{-2})$ and the angular coefficient of $|\delta Y|$ is bounded. The negative contribution $-(C_3/\mu_0)(\mu_0-O(1))|\delta Y|$ absorbs this last term for a sufficiently large fixed $C_3$. This argument also applies with the error term set to zero. The integral of $(\mathcal F_x^{\rm ref})_+$ is $O(\log m)$ over the full real time. On the first segment it is bounded by integrating $C(u+\epsilon^2)/u^2$ in $u$, on the middle segment time is bounded, and throughout the last segment $\mathcal F_x^{\rm ref}$ is negative by reducing $d_2$. The remaining terms integrate to $O(1)$.

Consequently the growth factor, even after converting back to an unweighted norm, is at most polynomial in $p$. By Cauchy the initial data (18.11) have derivatives at most polynomial in $p$ on a smaller tube. Choosing $J$ sufficiently large closes the $p^{-2}$ bootstrap by Gronwall for both real-time systems with complex initial data in these discs. Comparing the two systems directly, now that both are in the bootstrap neighborhood, gives error bounded by a polynomial times (18.10). Their outputs depend holomorphically on initial $q$ there, and the autonomous one agrees with the continuation constructed above by the identity theorem. Passing to physical coordinates and the logarithm costs at most $e^{C m}$ since $|u_0^{\,\mathrm{out}}|\ge e^{-C m}$. This proves (18.14). The logarithm chosen with real values on the real interval is legitimate since the real tangents remain strictly positive. By Cauchy, the derivative of the error on a half tube obeys the same estimate after reducing $c$.

**Why two widths are necessary.** The exact solution has only been continued on polynomially narrow discs. The wider discs belong to the autonomous **comparison** solution. The exponential estimate on the narrow discs is what allows the two terms to be used together after $p$ differentiations. The final inversion, extension and capture are in [part D](18d-landing.md).
