# Exact forward motion at weak coupling in BLTP electrodynamics

**Result for [PC-4751](https://openrsi.foundation/openrsi-physics/#commons/p/PC-4751).** Let $m_b>0$. For every nonzero field and
$$
0<b=\frac{\kappa e^2}{m_b c^2}\le \frac1{16}
$$
the longitudinal solution with the specified rest history exists uniquely for all future times. Its velocity is strictly increasing from zero to $c$. There are no reversals at any positive time. Moreover $q(t_{\rm phys})=ct_{\rm phys}-L+O(1/t_{\rm phys})$ for some finite $L>0$. The constant $1/16$ is a sufficient threshold, with no smallness condition on the field.

The motivation comes from [Carley and Kiessling](https://arxiv.org/abs/2303.01720) and §6 of [McGuigan and Kiessling](https://arxiv.org/abs/2506.08799). We do not extend the truncated force approximations to large time. We use the full retarded force in [Hoang et al.](https://arxiv.org/abs/1902.06386), §5, equations (48)–(49). Their Theorem 28 assumes a continuous external force that vanishes in the distant past. Below we treat the right-hand initial value problem at release directly.

## 1. Exact equation

Choose the axis along the applied force. For longitudinal motion the vector cross products vanish in (48)–(49). Rest prior to release supplies the retarded electrostatic field with zero magnetic field. The applied homogeneous field is included as a separate constant force for future times. Put
$$
t=\kappa c t_{\rm phys},\quad x(t)=\kappa q(t_{\rm phys}),\quad
E=\frac{|e|\,|\mathbf E|}{m_b\kappa c^2}>0,\qquad p=\frac{x'}{\sqrt{1-(x')^2}}.
$$
Set $x=p=0$ for $t\le0$. For lag $T>0$ write $s=t-T,\ X=x(t)-x(s),\ D=\sqrt{T^2-X^2}$. With $P(z)=J_1(z)/z$ and $K(z)=J_2(z)/z^2$ extended at zero, the exact equations are
$$
 v=x'=\frac p{\sqrt{1+p^2}},\qquad \alpha=p'=E-bG(t),\qquad
 G(t)=\int_0^\infty K(D)\,[X-Tv(s)]\,dT. \tag{1}
$$
Indeed the dimensional self-force is $-e^2\kappa^2 G$ and the mechanical side is $m_b\kappa c^2 p'$. Derivatives at release are taken from the right. In particular $\alpha(0+)=E$.

## 2. An integrable bound for the primitive of the force kernel

The regular Bessel system follows directly from the defining series,
$$
P(0)=1/2,\quad K(0)=1/8,\quad P'=-zK,\quad zK'=P-4K .
$$
We need the explicit bound
$$
\int_0^\infty |P(z)|\,dz \le 5/2+2/\sqrt5<7/2. \tag{2}
$$
First $(P^2+(zK)^2)'=-6zK^2$, hence $|P|\le1/2$. To initialize the large-$z$ estimate, set
$$
S_{\nu,j}=\sum_{i=0}^j \frac{(-1)^i z^{2i}}{2^{\nu+2i} i!(i+\nu)!},
\qquad P_j=S_{1,j},\quad K_j=S_{2,j}.
$$
Starting with $P\le P_0$, compare $(z^4K)'=z^3P$ with $(z^4K_j)'=z^3P_j$, then compare $P'=-zK$ with $P_{j+1}'=-zK_j$. Each pair of comparisons switches the direction. In particular $P_7\le P\le P_6$ and $K_5\le K\le K_6$. Rational evaluation gives $-0.066\le P(5)\le0$ and $0\le K(5)\le0.002$.

For $z\ge5$ define $Y=zP$, $U=\frac32 P-z^2K$, $H=1-3/(4z^2)$. Then
$$
 Y'=U-Y/(2z),\qquad U'=-U/(2z)-HY .
$$
The useful energy and its exact derivative are
$$
 \mathcal H=z\left(Y^2+U^2/H\right),\qquad
 \mathcal H'=-\frac{3U^2}{2z^2H^2}.
$$
At 5 the energy is at most $5(0.33^2+0.149^2/0.97)<1$. This gives $|P(z)|\le z^{-3/2}$ for $z\ge5$, proving (2). It also gives $K(z)=O(z^{-5/2})$.

## 3. A bound proportional to the applied force

Fix observation time $t>0$. Use $D$ as coordinate, which increases from zero to infinity because $D_T=(T-Xv(s))/D>0$. Define
$$
 w(D)=\sqrt{1+p(s)^2}\,X-Tp(s),\qquad
 R(D)=\frac{w(D)}{\sqrt{D^2+w(D)^2}}=\frac{X-Tv(s)}{T-Xv(s)} .
$$
The identity follows by squaring the positive denominator. Let $d=\sqrt{t^2-x(t)^2}$. Then $w(0)=0$ and
$$
 w'(D)=D\alpha(s)\quad (0<D<d),\qquad w(D)=x(t)\quad(D\ge d).
$$
Indeed differentiation at fixed $t$ gives $w_T=(T-Xv(s))\alpha(s)$, cancelling the Jacobian. Equation (1) becomes
$$
 G(t)=\int_0^\infty D K(D)R(D)\,dD .
$$

Suppose $0\le\alpha(s)\le2E$ for $0<s<t$. Then $0\le w(D)\le ED^2$, $0\le w'(D)\le2ED$ except at the possible corner $d$, and $R$ extends continuously to zero with value zero. In particular
$$
 R'=\frac{D^2w'-Dw}{(D^2+w^2)^{3/2}},\qquad |R'|\le2E.
$$
The two nonnegative terms in the numerator are each at most $2ED^3$. Since $P'=-DK$ in this coordinate, integration by parts and (2) now give
$$
 G(t)=\int_0^\infty P(D)R'(D)\,dD,\qquad |G(t)|\le 7E. \tag{3}
$$
There is no jump term at $d$. The boundary at infinity vanishes by $|R|\le1$ and $P\to0$. In Lean, the two signs of the same estimate are proved by differentiating the finite integral plus $PR$ and comparing it with explicit primitives on each side of 5.

At any first contact $|\alpha(t)-E|=E/2$ the prior assumptions hold. But (3) implies $|\alpha(t)-E|\le7bE\le7E/16<E/2$, a contradiction. The acceleration is continuous by the existence proof below. Thus for every $t>0$,
$$
 E/2< p'(t)<3E/2,\qquad p(t)\ge Et/2 .
$$
Consequently $v'=p'/(1+p^2)^{3/2}>0$ and $v\to1$. In fact, writing $\gamma=\sqrt{1+p^2}$,
$$
0<1-v=\frac1{\gamma(\gamma+p)}\le\frac{2}{E^2t^2}.
$$
The finite positive limit of $t-x(t)$ is therefore $\int_0^\infty(1-v)\,dt$ with remainder at most $2/(E^2t)$. Dividing this limit by $\kappa$ gives the asserted physical lag $L$.

## 4. Global construction for the release initial data

The following proof does not need the bootstrap estimates. Let $p$ be any continuous input, zero for negative times and at zero, and obtain $x$ by integrating $v=p/\sqrt{1+p^2}$. Compare with a second input using $\delta_t=\sup_{s\le t}|p(s)-\tilde p(s)|$. Since $p\mapsto v$ has derivative at most one, at every positive lag
$$
 |X|\le t,\quad |X-\tilde X|\le t\delta_t,\quad
 |X-Tv(s)|\le 2t,\quad
 |(X-Tv(s))-(\tilde X-T\tilde v(s))|\le 2t\delta_t .
$$
For $T>t$ the past velocities vanish, which is essential to these estimates.

The bounds in §2 and the system for $P,K$ imply
$$
 (1+z^2)|K(z)|\le 10,\qquad (1+z^2)|P(z)-4K(z)|\le10 z^2 .
$$
For example on $[0,1]$ use $P_1\le P\le P_0$ and $K_1\le K\le K_0$ to obtain $|P-4K|\le z^2$. Above one use $|P|,|zK|\le1/2$. For the first inequality use $K_1\le K\le K_0$ up to 5, and the bound on $U$ thereafter. If $0\le u\le v$ and $C(1+u^2)\ge10$, then $|K(v)-K(u)|\le C(v^2-u^2)$ by differentiating $Cz^2\pm K(z)$.

Take $\rho(T)=(1+T^2)^{-1}$ and $C=10(1+t^2)\rho(T)$. Since $T^2=D^2+X^2$ this $C$ works for both distances. Moreover $|D^2-\tilde D^2|\le2t^2\delta_t$. Hence the integrand in (1) is bounded in absolute value by $A(t)\rho(T)$ and its change by $A(t)\rho(T)\delta_t$, where
$$
 A(t)=10(1+t^2)(2t+4t^3),\qquad M(t)=A(t)\int_0^\infty\rho(T)\,dT.
$$
This proves convergence and continuity by dominated convergence locally in time. It gives $|G[p](t)|\le M(t)$ and $|G[p](t)-G[\tilde p](t)|\le M(t)\delta_t$.

Define $W(t)=\exp\int_0^t8(1+E)(1+M(r))\,dr$. For bounded continuous $z$ on $\mathbb R$, put $p(t)=W(t)(z(\max(t,0))-z(0))$. Send $z$ to the bounded continuous function
$$
 \Phi z(t)=W(t)^{-1}\int_0^{\max(t,0)} (E-bG[p](s))\,ds .
$$
The output is zero on the past and bounded by one in absolute value because the integrand is bounded by $W'$ on positive times. For two inputs, $\delta_t\le2W(t)\|z-\tilde z\|_\infty$. The two integrands differ by at most $2bM(t)W(t)\|z-\tilde z\|_\infty\le W'(t)\|z-\tilde z\|_\infty/2$. Integration gives a contraction with factor $1/2$. The unique fixed point has $z(0)=0$ and yields a global solution of (1), continuously differentiable for positive times with the required right derivative. Conversely every solution has $|p(t)|\le W(t)$ and yields a fixed point $p/W$, so the trajectory is unique.

The same normalization of the kernel and invariant-distance coordinate was developed in our companion study of negative bare mass, PC-5596. The present argument needs the stronger integrable decay estimate (2), a two-sided estimate proportional to $E$ and a different momentum equation. This directory includes all required proofs.

## Final Lean theorem

The theorem `BLTP.pc4751_physical` in `Original.lean` uses `MotionLaw` from `Dimensional.lean`. The solution class consists of continuously differentiable trajectories with subluminal velocity, zero past and the pointwise momentum equation at every positive time. The integral is a limit with its lower endpoint tending to negative infinity. The numerator in the history density vanishes at the upper endpoint. The Lean quotient assigns zero there. For earlier times the invariant distance is strictly positive. `Path.history` changes variables on finite intervals before taking the limit. `Solution.restore` proves the physical equation. Conversely `MotionLaw.normalize` reconstructs momentum from velocity and `MotionLaw.reduce` identifies the improper integral and recovers the normalized derivative. Thus uniqueness applies to every trajectory in this class.
