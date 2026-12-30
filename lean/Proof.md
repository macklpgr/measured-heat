# A direct comparison at three durations

This is the argument checked in the [Lean project](README.md). It gives a second way to prove the finite concavity theorem, using only heat equations on a finite set and a scalar inequality.

Let $A$ be real symmetric with nonnegative off-diagonal entries. Write $U_d=\langle f,e^{dA}g\rangle$ for nonnegative unit vectors $f,g$. First assume that all their entries are positive. Fix positive durations $a,b,t$ and weights $p,q\ge0$ such that

$$
p+q=1,\qquad pa^2+qb^2=t^2.
$$

We will prove $t\log U_t\le pa\log U_a+qb\log U_b$.

## 1. The scalar inequality

For real $a,t,w,z$,

$$
\left(atw-\frac{a^2+t^2}{2}z\right)\sinh z
\le a^2(\cosh w-\cosh z).
$$

When $z>0$, use the tangent inequality

$$
2(\cosh w-\cosh z)\ge (w^2-z^2)\frac{\sinh z}{z}.
$$

Indeed, $\sinh r/r$ increases on positive reals since the numerator $r\cosh r-\sinh r$ of its derivative starts at zero and has derivative $r\sinh r$. Integrate the resulting comparison between $z$ and $|w|$, or apply the mean-value theorem. After multiplying the tangent inequality by $a^2/2$, the excess needed for the first display is exactly $(aw-tz)^2\sinh z/(2z)\ge0$. Reflect both $w,z$ if $z<0$. At zero use $\cosh w\ge1$.

[Jump.lean](Jump.lean) proves this inequality and also the scalar jump sign from the manuscript.

## 2. Compare the potentials

For $r\in[0,1]$ write

$$
k=e^{rtA}f,\quad h=e^{(1-r)tA}g,\quad v_d=e^{(1-r)dA}g,\qquad
\theta_{d,i}=\log v_{d,i}-\tfrac12(\log k_i+\log h_i).
$$

The weights $k_i h_i$ sum to $U_t$ by symmetry. They are positive, as is each $v_{d,i}$, by adding a scalar to the diagonal and using the exponential series. Define

$$
F_d(r)=\sum_i k_i h_i\theta_{d,i}.
$$

The equations $k'=tAk$, $h'=-tAh$ and $v_d'=-dAv_d$ give the following contribution to $F_d'$ from the ordered pair $i,j$, before multiplication by $A_{ij}$,

$$
t(k_jh_i-k_ih_j)(\theta_{d,i}-1/2)
-dk_ih_i\frac{v_{d,j}}{v_{d,i}}.
$$

Add the reverse orientation. Put $m=\sqrt{k_ih_ik_jh_j}$, $z=\theta_{t,j}-\theta_{t,i}$ and $w_d=\theta_{d,j}-\theta_{d,i}$. The two terms sum to

$$
2m(tw_d\sinh z-d\cosh w_d).
$$

The scalar inequality bounds $d$ times this sum by

$$
2m\left(\frac{d^2+t^2}{2} z\sinh z-d^2\cosh z\right).
$$

This expression is affine in $d^2$ and is exact at $d=t$. On the diagonal the comparison is always an equality, so a negative diagonal causes no difficulty. Combine the estimates at $a,b$ with weights $p,q$. The common quadratic mean condition gives

$$
paF_a'+qbF_b'\le t F_t'.
$$

[Pair.lean](Pair.lean) and [Flow.lean](Flow.lean) prove this comparison, including the symmetrization and differentiation of finite sums.

## 3. The endpoint terms

All three terminal potentials equal $F_t(1)$. The log-sum inequality at the initial endpoint gives

$$
F_d(0)-F_t(0)
=\sum_i f_i h_i(0)\log\frac{v_{d,i}(0)}{h_i(0)}
\le U_t\log(U_d/U_t).
$$

Here the weights divided by $U_t$ form a probability vector. Applying the same argument at the two ends with the unit vectors $f,g$ gives

$$
2F_t(0)\ge U_t\log U_t,\qquad 2F_t(1)\le -U_t\log U_t.
$$

Let $D=t-pa-qb\ge0$. The derivative comparison and the endpoint bounds now imply

$$
\begin{aligned}
U_t\big[pa\log(U_a/U_t)+qb\log(U_b/U_t)\big]
&\ge pa(F_a(0)-F_t(0))+qb(F_b(0)-F_t(0))\\
&\ge -D(F_t(1)-F_t(0))\\
&\ge D U_t\log U_t.
\end{aligned}
$$

Divide by $U_t>0$ and rearrange. This proves the desired concavity. See [Endpoints.lean](Endpoints.lean) and [Three.lean](Three.lean).

## 4. Removing positivity and obtaining derivatives

For nonnegative initial vectors, shift the diagonal to make every entry of the matrix nonnegative. If the measurement is positive at some positive time then a term of the shifted exponential series is positive there. That term is positive at every positive time. Normalize the vectors obtained by adding a positive constant to every coordinate and let it tend to zero. The three-duration inequality passes to the limit. [Kernel.lean](Kernel.lean) and [Concavity.lean](Concavity.lean) implement these steps.

If $A$ is dissipative, the derivative of the squared norm of a heat solution is nonpositive. Thus $U_t\le1$. The concave function $F(x)=\sqrt x\,s(\sqrt x)$ with $s(t)=-\log U_t$ is nonnegative. Its tangent at $x>0$ stays nonnegative on the whole positive half-line, so $0\le xF'(x)\le F(x)$. Using

$$
F'(t^2)=\frac{s(t)+t s'(t)}{2t}
$$

gives $|t s'(t)|\le s(t)$. The displayed quotient is nonincreasing in $t>0$, hence $t^2s''(t)\le s(t)-t s'(t)\le2s(t)$. For a symmetric substochastic $S$, summing $2v_i v_j\le v_i^2+v_j^2$ against $S_{ij}$ proves dissipativity of $S-I$. [Differential.lean](Differential.lean), [Finite.lean](Finite.lean), [Saglam.lean](Saglam.lean) and [Boundary.lean](Boundary.lean) cover the derivatives, the specialization and the boundary cases.
