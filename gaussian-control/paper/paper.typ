#import "style.typ": *
#show: paper.with("10.5281/zenodo.25655941", "Entanglement in Gaussian control", "Entanglement improves the fully Gaussian vector Witsenhausen problem", [
We consider two controllers with an isotropic Gaussian source, additive Gaussian noise and Euclidean quadratic cost. In dimension four, at every sufficiently large fixed source variance and all sufficiently small positive effort weights, the optimal nonsignalling, quantum and classical costs are strictly ordered. A pure state of Schmidt rank five suffices for the quantum improvement. The first nonlinear gain over affine control has a classical coefficient given by a spherical code. A conjugate representation of the 600-cell beats that coefficient. A dimension-independent bound on the receiver's quantum states separates the quantum and nonsignalling gains.
])
#let tr = math.op("Tr")
#let limsup = math.op("lim sup", limits:true)
#let liminf = math.op("lim inf", limits:true)
#let ns = math.upright("NS")
#let cl = math.upright("C")
#let qu = math.upright("Q")
#let aff = math.upright("aff")
#let E = math.bb("E")
#let Pr = math.op("Pr")
#let id = math.upright("I")
#let supp = math.op("supp")
#let Var = math.op("Var")

= The model and the separation

In Witsenhausen's two-stage problem [1], a change in the first action can convey information to the second controller. A different question is whether the controllers can exploit shared entanglement while keeping their physical channel fixed. Nguyen Truong, McKague and Wehner [2] exhibited such an advantage in a family of discrete control circuits. We consider the homogeneous Gaussian vector problem with unrestricted real actions. Our proof compares the first gain beyond the best affine policy, a much smaller quantity than the leading total cost.

Let $X tilde cal(N)(0,sigma^2 I_d)$ and $N tilde cal(N)(0,I_d)$ be independent. The first controller sees $X$ and produces $U$. The second sees $Y=U+N$ and produces $V$. The objective is
$ J=t E norm(U-X)^2+E norm(U-V)^2, quad t>0. $
Write $J_cl,J_qu,J_ns$ for the infima with classical, quantum and nonsignalling resources, respectively. The first class admits private and shared randomness. Averaging over the seeds shows that deterministic policies suffice for its infimum. The quantum class uses a normal state on a tensor product and local positive operator-valued measures depending measurably on the two observations. The last class allows every probability kernel $gamma(d u,d v ∣ x,y)$ with first marginal depending only on $x$ and second marginal only on $y$. For all three classes the physical law is
$ P_X (d x) phi_d (y-u) d y thin gamma(d u,d v ∣ x,y), $ <law>
where $phi_d$ is the standard Gaussian density. The first marginal condition gives normalization and independence of the physical noise from the sender variables. The second condition holds before weighting by the channel likelihood. It need not hold after conditioning on a rare sender event.

#th[Theorem 1][There is a finite $sigma_0>1/2$ such that, in dimension four, for every fixed $sigma>sigma_0$ and all $0<t<t_0 (sigma)$,
$ J_ns < J_qu < J_cl. $
One fixed pure state of Schmidt rank five suffices to beat the classical infimum throughout this regime.]

== The gain scale

Throughout, $sigma>1/2$ is fixed and $t$ tends to zero. Let $J_0$ denote the best affine cost. Its encoder is $u=a_0 X$, its decoder $b_0 Y$, with
$ b_0=(a_0^2 sigma^2)/(1+a_0^2 sigma^2), quad a_0=t+O(t^2), quad b_0=O(t^2). $
Indeed the optimal affine decoder is the Gaussian posterior mean. Removing translations and taking a singular value decomposition reduces the optimization to minimizing
$t sigma^2 (1-x)^2+x^2 sigma^2/(1+x^2 sigma^2)$ over each singular value. Comparison with zero forces the minimizer to tend to zero, where the stationary equation has a unique small solution.

Use the scalar normalization of Ganz [3, §8], with $phi=phi_1$ and $Q$ the upper standard normal tail. Set
$ R=sqrt(2 log(1/t)), quad b=(4sigma)/(4sigma^2-1), quad a=2sigma b, quad c=a-1, $
$ alpha=b^2, quad lambda=(a+1)/(2sigma), quad C=(2sigma)/b, quad theta=c/a, $
$ U_0=b R+lambda (log R)/R, quad T_0=2sigma U_0, quad Y_0=c R+a (log R)/R, quad P=phi(U_0)/R. $
Thus $a>2$, $c^2=1+alpha$, $b lambda=a c-2$ and $P=t^(alpha+o(1))$. For nonnegative $s,z$ write $H(s,z)=(s z)/(s+z)$, with $H(0,0)=0$. Define
$ K=a^2 integral_RR H(e^(-c x), phi(0)e^x) dif x, $
$ Psi(m,z)=a m [C(1-log(b m))-z]-K m^theta e^(-theta z), quad Psi_* = max_(m>0,z in RR) Psi(m,z). $ <psi>
The integral is finite by exponential decay on both sides. For fixed $m$, the maximum over $z$ occurs at $z=theta^(-1) log((theta K)/a)+(1-theta^(-1)) log m$. The remaining expression has the form $a m (A-B log m)$ with $B=C-(1-theta)/theta>0$. Thus the maximum is finite and positive. The scalar gain in [3] is asymptotic to $2 Psi_* t P$.

Let $M_d (a)$ be the largest cardinality of a subset of the sphere of radius $a$ with pairwise distances at least two. Put $theta_0=arcsin(1/a)$, and let $f_d$ be the normalized area of a cap of angular radius $theta_0$ on the unit sphere. For any policy class $L$, write $g_L=(J_0-J_L)/(Psi_* t P)$.

#th[Theorem 2][For every fixed $d>=1$ the classical gain satisfies $lim_(t arrow.b 0) g_cl=M_d (a)$. For $d>=3$,
$ limsup_(t arrow.b 0) g_qu <= U_d < 1/f_d <= liminf_(t arrow.b 0) g_ns, $ <shape>
where $U_d$ is the kernel ratio constructed in Section 6. Moreover, for any finite set of distinct unit vectors $e_i$, take a finite-dimensional density matrix $rho$ and positive operators $0<=S_i<=rho$ with supporting projections $P_i$. Require $P_i P_j=0$ whenever $i!=j$ and $norm(a e_i-a e_j)<2$. If $w_i=tr S_i>0$ and $beta_i=tr(rho P_i)$, then
$ liminf_(t arrow.b 0) g_qu >= sum_i w_i^(a-1) / beta_i^(a-2). $ <steer>
]

For $d>=2$ a regular hexagon in a coordinate plane and both directions of each remaining axis give $M_d (a)>=2d+2$. Thus the vector optimum improves strictly on independent scalar policies for small $t$, since $M_1 (a)=2$. The steering lower bound applies in every dimension, as does the nonsignalling lower bound from Section 3. Section 8 gives the sharper planar result.

The strict inequalities concern the costs at positive $t$. No assertion of a fixed ratio between the total costs, or of quantum advantage in the original scalar model, is needed.

= A rank-five witness in four dimensions

We deduce Theorem 1 from Theorem 2 before proving the analytic estimates. At $a=2$, the four-dimensional kissing number theorem of Musin [4] gives $M_4 (2)=24$. The accompanying Lean proof verifies the upper bound independently with an integer certificate for the three-point bound [5]. The largest possible minimum chord length for 25 unit vectors is attained by compactness and is strictly below one. Consequently $M_4 (a)=24$ on a right neighbourhood of 2. As $sigma$ increases to infinity, $a$ decreases to 2.

Let $tau=(1+sqrt(5))/2$ and $eta=tau-1=1/tau$. Take the following unit vectors in $RR^4$.

#align(center)[#table(columns:(auto,1fr),align:(right,left),stroke:none,inset:4pt,
table.hline(stroke:.6pt+ink),[*Count*],[*Coordinates*],table.hline(stroke:.35pt+ink),
[8],[Signed coordinate vectors.],
[16],[All sign choices on $(1,1,1,1)/2$.],
[96],[Even coordinate permutations of $(0,1,tau,eta)/2$ with arbitrary signs on the three nonzero entries.],
table.hline(stroke:.6pt+ink))]

These 120 distinct vectors are denoted by $e_i$. Their pairwise inner products for distinct indices belong to
$ {-1,0,plus.minus 1/2,plus.minus tau/2,plus.minus eta/2}. $
Here is a direct check. Double all coordinates. Products involving an axis or two sign vectors are immediate. A sign vector against the last orbit gives a signed sum of $1,tau,eta$. For two vectors in the last orbit fix the first by symmetry. The identity permutation gives signed sums of $1,tau^2,eta^2$, with $tau^2=1+tau$ and $eta^2=2-tau$. A double transposition gives two equal unsigned products. A three-cycle fixing the zero gives the three terms $tau,eta,1$. A three-cycle moving zero leaves one entry $p$ fixed and gives $p^2$ and the product of the other two nonzero entries. The possibilities up to a common sign are $1 plus.minus 1$, $tau^2 plus.minus eta$ and $eta^2 plus.minus tau$. Dividing by four gives the list, with $+1$ excluded for distinct vectors.

For $a>2$ sufficiently close to 2 the strict conflicts are exactly those with inner product $tau/2$, since $1/2 < 1-2/a^2 < tau/2$. Conjugate the coordinates in $QQ(sqrt(5))$ by $tau mapsto -eta$ and denote the resulting unit vectors by $e_i'$. Their inner product on a conflict is $-1/(2tau)$. Put
$ h=1/(2tau+1)=sqrt(5)-2, quad v_i=(sqrt(h),sqrt(1-h)e_i'), quad P_i=v_i v_i^*. $
Then $P_i P_j=0$ on every conflict. Choose a reduced state with spectrum
$ rho="diag"(l,(1-l)/4,(1-l)/4,(1-l)/4,(1-l)/4), quad l=21/100. $
The largest multiple of $P_i$ dominated by $rho$ is $S_i=w P_i$, where
$ w=(h/l+(4(1-h))/(1-l))^(-1), quad beta=l h+(1-l)(1-h)/4. $
Indeed, conjugation by $rho^(-1/2)$ reduces the bound to the norm of a rank-one operator. We have $w>1/5$ since $h>21/100$, as follows by squaring $2.21<sqrt(5)$. At $a=2$ the summand in @steer is $w$. By continuity, the same fixed state satisfies
$ 120 w^(a-1)/beta^(a-2)>24 $
on a right neighbourhood of 2. Intersect the three neighbourhoods above. For any fixed $sigma$ giving $a$ in that intersection, @shape and @steer separate the normalized gains strictly, reversing the order for the costs. This proves Theorem 1. #qed

= Achievable gains

== Rare source events

For each of finitely many distinct directions $e_i$ fix $m_i>0$, $z_i in RR$. Set
$ s_i=-log(b m_i)/b, quad h_i=T_0+z_i/R, quad
D_i={(e_i dot X) / sigma >= U_0+s_i/R}. $
Assign overlaps to the earliest index, obtaining disjoint events $T_i$. With $s=R((e_i dot X)/sigma-U_0)$, the density in $s$ divided by $P$ is
$ exp(-(U_0/R)s-s^2/(2R^2)). $
On $s>=s_i$ the density and its first moment admit an integrable exponential majorant. Two projections with correlation $r<1$ have joint tail bounded by $exp(-U_0^2/(1+r)+O(log R))$ by taking their sum, unless $r=-1$, when the events are disjoint for small $t$. Thus the discarded probability is $O(P t^xi)$ for some $xi>0$. For any event $D$ of probability $q$, integrating the Gaussian radial tail gives $E[norm(X)^2 bold(1)_D]<=O(q log(e/q))$. Hence the trimming also has negligible first and second moments at the scales used below.

Consequently $p_i=Pr(T_i) tilde m_i P$. Replacing $a_0 X$ by the plateau $h_i e_i$ on $T_i$ saves effort, divided by $t P$, equal to
$ a m_i [C(1-log(b m_i))-z_i]+o(1). $ <effort>
This follows from $2 e_i dot X-h_i=(2sigma s-z_i)/R$ and integration of $s e^(-b s)$. The term involving $(a_0^2-2a_0) norm(X)^2$ contributes $O(t R^2)$ after normalization.

== Local implementations and missed labels

For a nonsignalling policy give the centres $a e_i$ weights $w_i$ of total at most one inside every open unit ball. Use the same maximizing pair $(m_i,z_i)$ in @psi for all $i$. On $T_i$ use the plateau with probability $w_i$, defaulting to the affine encoder otherwise. At observation $y$ consider candidates within $(1+delta)R$ of $y$, where $0<delta<a-2$ is fixed. In increasing order of distance, offer each candidate its full weight if this keeps the total at most one. Use fixed tie-breaking. Whenever $i$ is offered, couple the sender's active branch exactly to receiver label $i$, matching two events of equal probability. Couple the remaining mass with the remaining labels. When $i$ is absent use the product coupling. These choices leave both static marginals local. For an integral packing take all weights one. The resulting nearest-candidate rule is classical.

For the quantum construction purify $rho$ on its support. On $T_i$ use the binary effect $(rho^(-1/2) S_i rho^(-1/2))^"T"$ to steer the active state $S_i$. The receiver offers a candidate precisely when its projection is orthogonal to all previously offered projections. Measure those projections and their complementary projection. An offered label $i$ has marginal probability $beta_i$ and is certain on its active state. In this construction the parameters $m_i,z_i$ may vary with $i$.

Under an active signal, missing the candidate radius has probability $o(t/R^2)$, even with the fixed polynomial moments required below. For a fractional offer rejected despite being a candidate, its centre and the earlier accepted centres have weight exceeding one. Their smallest enclosing radius in leading coordinates is at least one. For a fixed such list, the inequalities that all earlier centres be nearer cut out a closed convex polyhedron in noise space. Every point of it has norm at least $h_i/a$, by common scaling. Its nearest point gives a separating halfspace. In the quantum case any incompatible earlier centre has leading distance at least two. The bisector is at distance at least
$ R+(1+1/a)(log R)/R-O(1/R) $
from the true centre, also for unequal heights, since $T_0=a R+(a+1)(log R)/R$. This is also the fractional halfspace bound. The one-dimensional tail is $O(t R^(-2-1/a))$. A finite union proves that the loss due to skipping is $o(t P)$ in cost. This tail prefactor is needed when two leading centres have distance exactly two.

== Paying the receiver's cost

Write $p_0$ for the affine output density and $B_i (y)=p_i phi_d (y-h_i e_i)$. Put $beta_i=w_i$ in the nonsignalling case. For an offered label set
$ v_i (y)=(beta_i p_0 (y)b_0 y+w_i B_i (y) h_i e_i)/(beta_i p_0 (y)+w_i B_i (y)). $
Use $b_0 y$ on the remaining outcome. To bound inactive tracking, integrate first against the full receiver marginal with the affine likelihood and subtract the nonnegative tracking of the hypothetical active part with that likelihood. Dropping the subtraction gives an upper bound. The posterior mean property cancels the cross term after full source integration. On adding the active tracking and completing the square, the resulting excess for label $i$ is at most
$ integral H(beta_i p_0 (y),w_i B_i (y)) norm(h_i e_i-b_0 y)^2 dif y + o(t P). $
All offered actions are $O(R)$ on their offer sets. Outside, the previous noise bounds control the loss, including the affine remainder.

The terms with $b_0$ are $O(t^2 P R^2)$ since $H<=w_i B_i$. Integrating out perpendicular coordinates uses $integral H(A f,B g)<=H(A,B)$ for probability densities $f,g$, by Cauchy–Schwarz applied to $H(s,z)=s-s^2/(s+z)$. At $v=Y_0+x/R$, the one-dimensional densities multiplied by $R/(t P)$ tend respectively to $e^(-c x)$ and $m_i phi(0)e^(x-z_i)$ before the factors $beta_i,w_i$. The affine variance is $1+O(t^2)$. Concavity of the logarithms gives integrable tangent majorants for the minimum, using the first density for $x>=0$ and the second for $x<=0$. A translation in $x$ now gives the normalized penalty bound
$ K beta_i^(1-theta)(w_i m_i)^theta e^(-theta z_i). $

For $beta_i=w_i$ this leaves $w_i Psi_*$ by @effort. In general set $m'=w_i m_i$, $z'=z_i-C log w_i$, then $m'=gamma m$, $z'=z-C log gamma$. The first term scales by $gamma$ and so does the penalty exactly when
$ gamma^(theta C-(1-theta))=w_i^(theta C) beta_i^(-(1-theta)). $
Since $theta C-(1-theta)=1/b^2$ and $(1-theta)b^2=a-2$, this gives @steer after optimizing $(m,z)$.

Finally a unit ball intersects the radius-$a$ sphere in a cap of angular radius at most $theta_0$, with equality in radius at centre norm $sqrt(a^2-1)$. Averaging cap weights over rotations gives the upper bound $1/f_d$ on fractional packing weight. Conversely partition the unit sphere into cells of vanishing mesh, assign their normalized areas to distinct representatives, and divide by the largest cap mass. Enlargement of each cap by the mesh bounds that mass uniformly by $f_d+o(1)$. Applying the preceding construction first at fixed mesh proves the nonsignalling lower bound in @shape.


= Reducing arbitrary policies to rare displacements

We prove the converse estimates along an arbitrary sequence of policies whose costs are within $o(t P)$ of the infimum in their class. Section 3 gives $J_0-J>=c_1 t P$ for some $c_1>0$. In this section $C_1,C_2,...$ denote finite bounds independent of the policy dimension. The notation $O_"sp" (t)$ means smaller than every positive power of $t$.

== Clipping and a change of likelihood

In the quantum case one can first work in finite dimension at each $t$. Truncate the receiver action, then the sender action. Finite second moments justify the first truncation by dominated convergence. For the second, the receiver is bounded and the part with changed sender action has a vanishing second moment under its local law. With bounded actions, the supremum of $phi_d (y-u)$ over permitted $u$ is integrable in $y$. The trace-norm approximation of a normal state by states of finite tensor support therefore approximates the cost as closely as desired, after integration against a quadratic Gaussian source envelope. We choose the combined error $o(t P)$.

Project $V$ onto the closed ball of radius $B=sqrt(L)R$ about $Y$. This local postprocessing cannot increase the tracking error when $norm(N)<=B$, since $U$ then belongs to the ball. Otherwise the new squared error is at most $(norm(N)+B)^2 <= 4 norm(N)^2$. The additional cost is bounded by four times the second moment of the noise on $norm(N)>B$, which is $o(t P)$ for sufficiently large fixed $L$.

Put $delta=U-u$, $r=V-b_0 Y$. Fix $kappa=1/4$, and let $D={norm(delta)>kappa R}$, $q=Pr(D)$. Use also a comparison law, indicated by a hat, in which the physical sender action becomes $u+delta'$ with $delta'=delta bold(1)_(D^c)$. Keep the original sender mark and static receiver kernel and change the likelihood in @law. Define
$ Z=u-b_0 Y, quad Z_0=(1-b_0)u-b_0 N, quad s=r-(1-b_0)delta'. $
Here $N=Y-u-delta'$ under the comparison law. Expanding the cost and using $t(a_0-1)+(1-b_0)^2 a_0=0$ gives
$ hat(J)-J_0=t E norm(delta')^2+hat(E) norm(s)^2-2 hat(E) [Z_0 dot r]. $

At zero displacement the cross term with $r$ vanishes by the affine posterior and receiver locality. For fixed $x$ and displacement $v$, the vector density $phi_d (y-u-v)(Z+b_0 v)$ integrates to $(1-b_0)u$. Its difference from the zero-displacement density therefore integrates to zero against a sender-only term. Subtracting the latter density in the cross term first, then replacing $r$ by $s$ in the difference, gives
$ hat(E)[Z_0 dot r]=hat(E)[s dot g], quad
g=b_0 delta'+Z(1-exp(-N dot delta'-norm(delta')^2/2)). $
For $h=kappa R$, completing the Gaussian square yields
$ hat(E) norm(g)^2 <= C_h E[(b_0^2+norm(u)^2)norm(delta')^2], quad C_h=C_1 (1+h^4) exp(h^2). $
Indeed integrate the derivative of $exp(-v N dot delta'-v^2 norm(delta')^2/2)$ from zero to one. Jensen's inequality followed by translation of the Gaussian by $-2v delta'$ gives a factor $exp(v^2 norm(delta')^2)$ times Gaussian polynomial moments of degree at most four after extracting $norm(delta')^2$.

Choose $epsilon=t^xi$ with $xi=1/4$, so that $2kappa^2+xi<1$. The region $norm(u)^2>t epsilon/(4 C_h)$ has superpolynomially small Gaussian moments, since the variance of $u$ is $O(t^2)$. Young's inequality on $D^c$ now retains half the sender penalty and a fraction $1-epsilon$ of the tracking penalty. On $D$ one has $g=0$, so the full $norm(r)^2$ remains. Replacing the comparison cost on $D$ by the actual cost cancels this last square. Write $E_A W=E[bold(1)_A W]$ and $D_s=E norm(delta')^2$. We obtain
$ J-J_0 >= & (t/2)D_s+(1-epsilon)hat(E)_(D^c) norm(s)^2 \
 &+t E_D [norm(delta)^2+2(a_0-1)X dot delta]+E_D norm(U-V)^2 \
 &+hat(E)_D [2Z dot r-norm(Z)^2]-O_"sp" (t). $ <clip>

== Where a useful displacement can occur

Under the comparison law on $D$, $Y=u+N$ and $norm(V-Y)<=B$. The absolute correction in the last line of @clip, conditional on sender data, is bounded by a constant times
$ a_0 norm(x)(B+1)+a_0^2 norm(x)^2+b_0 (B+1+a_0 norm(x))+b_0^2. $
When $norm(x)<=eta R$ for sufficiently small fixed $eta>0$, the effort term absorbs this correction and retains a positive multiple of $t norm(delta)^2$. Elsewhere complete the square, retaining a smaller multiple and losing at most $C_1 t norm(x)^2$. Consequently $J_0-J<=C_2 t q log(e/q)+O_"sp" (t)$. Also $q$ tends to zero, by the bounded sender second moment from the effort bound $J<=J_0=O(t)$. Thus $-log q/log(1/t)<=alpha+o(1)$, and
$ D_s+E_D norm(delta)^2=O(q R^2), quad
hat(E)_(D^c) norm(s)^2+E_D norm(U-V)^2=O(t q R^2). $ <coarse>

Here is a quantitative version of the exclusion step. Put $x'=X/R$ and $u'=U/R$. On every compact set of pairs with $x'!=0$, $u'!=0$ on which the inequality
$ norm(u') >= g(norm(x')), quad g(r)=1+sqrt(1+r^2/sigma^2) $ <exclude>
fails strictly, the mass belonging to $D$ is at most $q t^v$ for some fixed $v>0$ and all small $t$.

Give $y'=y/R$ a reference distribution $nu$ with a continuous positive bounded density. Let $Q_t (y')$ be the static receiver probability of $norm(V)>3z R$ at $R y'$, for small fixed $z>0$. The sender event $D^c$, $norm(delta)<=z R$, $norm(u)<=z R$ has complement of mass $O_z (q)+O_"sp" (t)$ by @coarse. On it a large receiver outcome forces $norm(s)>=z R$ on bounded observation sets for small $t$. The channel likelihood there is bounded below on $norm(y')<=r_0$ by a constant times $R^d t^((r_0+2z)^2)$ relative to $nu$. Therefore
$ integral_(norm(y')<=r_0) Q_t (y') dif nu <= C_z q(1+t^(1-(r_0+2z)^2)/R^d)+O_"sp" (t). $ <local>

Consider a compact box $I$ of scaled sources away from zero and put $xi_I=inf_(x in I) norm(x)^2/sigma^2$. For any sender event $A subset.eq D inter {X/R in I}$ with mass $q_A>0$, the conditional static receiver tail is bounded by
$ Pr(X/R in I) Q_t (y')/q_A. $ <drop>
Indeed, discard the restriction to $A$ only after restricting the source. Receiver locality gives the numerator and sender locality makes the denominator independent of $y'$. The source factor is at most $t^(xi_I+o(1))$.

Around any such pair, take a product box with source part $I$ and an open observation ball with $norm(y')<=r_0$, $norm(y'-u')<=tau<1$ throughout the box. Indeed the balls of radii $1$ and $g(norm(x'))-1$ about $u'$ and zero intersect. By shrinking the boxes and taking $z$ small we can require $(r_0+2z)^2<1+xi_I$ and $norm(u')>3z$ with uniform slack. Choose $v>0$ smaller than $xi_I$, $1+xi_I-(r_0+2z)^2$ and $1-tau^2$. If the sender box on $D$ has mass at least $q t^v$, @local and @drop force the conditional static receiver tail to vanish in measure on the ball. Thus the actual tracking cost is at least a constant times $q R^2 t^(v+tau^2)$, contradicting @coarse. A finite subcover and a decrease of $v$ prove the assertion.

We next estimate the correction on $D$. Let $E_0$ denote the law obtained by setting the physical sender action to $u$ everywhere while retaining the original marks. It coincides with the comparison law on $D$. By the receiver cap, independence of the new noise and the Gaussian event moment bound,
$ E_(0,D) norm(r)^2=O(q R^2), quad E_(0,D) norm(Z)^2=O(t^2 q R^2). $
The first bound extends to $hat(E) norm(r)^2$ by @coarse. To return to $E_0$ on the entire space, write $n=y-u$. Where $(1+norm(n)^2)norm(delta')^2<=1$, the ratio $phi_d(n)/phi_d(n-delta')$ is at most $exp(2)$. On the complement bound its indicator by $(1+norm(n)^2)norm(delta')^2$ and use $norm(r)<=B+norm(u)+norm(n)$. Integrating in $n$ gives
$ E_0 norm(r)^2 <= exp(2) hat(E) norm(r)^2
  + O(E[(1+B^2+norm(u)^2)norm(delta')^2])=O(q R^4). $
For the last estimate split at $norm(X)=M R$. On the inner part use @coarse. On the outer part use $norm(delta')<=kappa R$ and take $M$ so large that the Gaussian tail second moment is $o(q)$.

Under $E_0$, given $Y=y$, the law of $X$ is Gaussian with mean $a_0 sigma^2 y/(1+a_0^2 sigma^2)$ and covariance $sigma^2 I_d/(1+a_0^2 sigma^2)$. The receiver marginal depends only on $y$ by locality. Thus on $norm(y)<=M R$ the restriction $norm(X)>=eta R$ for fixed $eta>0$ gains a factor $O(t^nu)$ in the receiver second moment for some $nu>0$. The remaining observation tail has arbitrarily high power decay by enlarging $M$. Hence on $D$ with $norm(X)>=eta R$ the absolute correction is $O(t q R^2)t^nu$ after decreasing $nu$, by Cauchy–Schwarz. For $norm(X)<eta R$ the corresponding $Z$ moment is $O((eta^2+t^2)t^2 q R^2)$. Letting $eta$ decrease yields a total correction $o(t q R^2)$.

Fix $1<L<a/2$. For $0<=r<=L$ the gap $g(r)-2r$ is at least $(2-1/sigma)(a/2-L)>0$ since $g(a/2)=a$ and $g$ is $1/sigma$-Lipschitz. On $D$ with $norm(x')<=L$ we have $norm(u')>=1/8$ eventually. If $norm(x')<1/32$ then $norm(u')-2norm(x')>=1/16$. Otherwise the pairs with $norm(u')-2norm(x')$ at most half the stated gap belong to a compact set violating @exclude, of mass at most $q t^v$ on $D$. Outside this exception the effort increment is at least a fixed positive multiple of $t R^2$, since it dominates $t norm(U)(norm(U)-2norm(X))$. Everywhere it is at least $-t norm(X)^2$. Thus @clip and the positive gain assumption imply
$ q R^2 <= C_L E[norm(X)^2 bold(1)_(norm(X)>=L R)] $
after absorbing the exceptional mass and correction. The right side is $O(t^xi)$ for every $0<xi<L^2/sigma^2$. Let $L$ increase to $a/2$. Together with the probability lower bound used in @coarse this gives
$ q=P t^(o(1)). $ <mass>

== Retained positive effort and central tracking

Fix $eta$ small as above. On $norm(X)<=eta R$ the correction is absorbed by effort. For $norm(X)>M R$ with $M>a/2$, the possible gain after completing the square is $o(t P)$ by the Gaussian tail. On the intermediate region the stronger outer estimate just proved is $o(t P)$ by @mass. The negative of the effort change divided by $t$ is at most $2X dot U-norm(U)^2$. Retain only its positive part on $D$ in the intermediate region.

For fixed small $epsilon_1>0$, the possible contribution from $norm(X)>(a/2+epsilon_1)R$ is $o(t P)$. Among the remaining profitable points, those with $norm(X)<(a/2-epsilon_1)R$ or $norm(U)<(a-3epsilon_1)R$ violate @exclude with uniform slack in scaled variables. This follows from $norm(U)<2 norm(X)$ and the strict inequality preceding @mass below the crossing. At and above the crossing the right side of @exclude is at least $a$. Cover this compact bad region by finitely many boxes as in the observation-ball argument. That argument still excludes $q_A>=q t^v$ for a sufficiently small fixed $v>0$, by choosing $v<xi_I$, $v<1+xi_I-(r_0+2z)^2$ and $v<1-tau^2$. Each discarded box therefore costs $o(t P)$ in potential gain. A diagonal choice of $epsilon_1$ tending slowly to zero leaves a sender set $G$ on which uniformly
$ norm(X)/R=a/2+o(1), quad norm(U)/R=a+o(1), quad (X dot U)/(R norm(U))=a/2+o(1). $
For this set,
$ J_0-J <= t E_G [2X dot U-norm(U)^2]-E_G norm(U-V)^2
-(1-o(1))hat(E)_(D^c) norm(s)^2+o(t P). $ <retain>

For every measurable observation set $W$ in the annulus $(c-e)R<=norm(y)<=(c+e)R+o(R)$ with $e>0$ small and fixed,
$ hat(E)_(D^c) norm(s)^2 >= (1-o(1)) integral_W phi_d (y) E_"static" norm(V)^2 dif y - o(t P). $ <central>
Indeed restrict to $norm(u),norm(delta)<=1/R^2$. The likelihood is then at least $(1-o(1))phi_d (y)$, and the omitted mass is $O(q R^6)+O_"sp" (t)$. The cap bounds $norm(r)$ by $O(R)$ in the annulus. For any fixed $lambda_1>0$, Young's inequality bounds $norm(V)^2$ by $(1+lambda_1)norm(s)^2+2(1+1/lambda_1)(norm(delta')^2+b_0^2 norm(y)^2)$. By @coarse the integrated errors are at most polynomial factors in $R$ times $(q+t^4)t^((c-2e)^2)$. Choose $e$ with $c-2e>1$ and $4+(c-2e)^2>c^2$. Since $c^2=1+alpha$, the errors are $o(t P)$ for every fixed $lambda_1$. Letting $lambda_1$ decrease proves @central. The estimates are uniform in $W$.

= The classical converse

== From separated cells to concentrated modes

Work with deterministic policies. Cover the scaled signal annulus on $G$ by a finite partition into cells of diameter at most $rho$, for fixed $0<rho ≪ epsilon<2/3$. Discard cells with mass below $P t^xi$ for small $xi>0$, losing $o(t P)$ in effort. No two remaining centres have distance in $[epsilon,2-epsilon]$. In fact, on a unit observation ball about their physical midpoint, each subdensity is bounded below by a constant times $P t^(xi+(1-epsilon/2+2rho)^2)$ for small $t$. Their conditional means lie in convex hulls separated by at least $(epsilon-2rho)R$. Completing the two squares gives a tracking lower bound equal to $H$ of the subdensities times this squared separation. Choose $rho,xi$ so that the total exponent is below one. This contradicts @coarse and @mass.

Join centres at distance below $epsilon$. A chain cannot cross the forbidden interval in a single step, so each component has diameter below $epsilon$ and different components have separation above $2-epsilon$. The number of components is at most $M_d (a)$ for sufficiently small fixed tolerances. Otherwise, after radial normalization, compactness would give a closed code of size $M_d (a)+1$.

For the conditional signal law $mu$ in a component, the minimum tracking risk is
$ 1/2 integral integral norm(u-v)^2 (integral (phi_d (y-u)phi_d (y-v))/(p_mu (y)) dif y) dif mu(u) dif mu(v), $
by the conditional variance identity, with $p_mu=phi_d * mu$. Since $p_mu<=phi_d (0)$, this is at least a constant times $exp(-"diam"(supp mu)^2/4) Var(mu)$. Summing with the component probabilities and using @coarse bounds the weighted sum of variances by
$ O(t q R^2) t^(-(epsilon+2rho)^2/2). $
Choose $zeta>0$ with $1-(epsilon+2rho)^2/2-2zeta>0$. Discard signals farther than $t^zeta$ from the component mean. By Chebyshev the discarded mass is $o(P/R^j)$ for every fixed $j$. Each surviving component is concentrated about $H_i e_i$ with $H_i=a R+o(R)$ and separated unit directions. Replacement by these centres in the gain term costs $O(t R t^zeta q)=o(t P)$.

== A uniform scalar comparison

Consider one such mode of mass $m P$, height $h=T_0+z/R$, direction $e_i$. Write $b_R=U_0/R$ and $C_R=2sigma/b_R$. On the variable $s=R((e_i dot X)/sigma-U_0)$ the projected source submeasure divided by $P$ has density bounded by $exp(-b_R s)$. Filling the right tail first maximizes its first moment, giving $m(1-log(b_R m))/b_R$. The effort gain divided by $t P$ is therefore bounded by
$ (h/R) m [C_R (1-log(b_R m))-z]. $ <potential>
It is also $O(m R^2)$ on the retained source region.

Take a window $|e_i dot y-Y_0|<=e R$ with perpendicular norm at most $log R$. For small fixed $e$ these windows are disjoint and satisfy @central. The likelihood for a retained signal there is at least $(1-o(1))phi_d (y-h e_i)$. Project the receiver onto $e_i$ and truncate to $[0,h-t^zeta]$. Both the central loss and the rare loss dominate the corresponding scalar squares with endpoints zero and $h-t^zeta$. Their pointwise minimum after weighting gives the factor $H$. Perpendicular Gaussian factors coincide and integrate to $1-o(1)$. Hence the penalty divided by $t P$ is bounded below by
$ (a^2+o(1)) integral_(|x|<=e R^2) H(A_R (x),B_R (x)) dif x, $ <penalty>
$ A_R (x)=R phi(Y_0+x/R)/(t P), quad B_R (x)=(R m)/t phi(Y_0+x/R-h). $

We give the uniformity argument because the quantum comparison will involve many modes with small weights. We have $z=o(R^2)$ and $m<=exp(o(R^2))$. If $log m<=-c_2 R^2$ along a subsequence for some $c_2>0$, the crude effort bound suffices. Otherwise pass to a subsequence with $|log m|=o(R^2)$. If $L=1+|log m|+|z|$ diverges, take the unit interval starting at $x_0=(z-log(m phi(0)))/a$. On it
$ log A_R=-c x+o(L), quad log B_R=log(m phi(0))+x-z+o(L). $
The errors are $O((L+log R)^2/R^2)$. Thus the penalty is at least a positive constant times $exp(theta(log m-z)-o(L))$. A positive limiting net gain requires $C_R log m+z<=O(1)$ and $m L$ bounded away from zero. For $log m$ bounded or tending to minus infinity this forces $z=-L+o(L)$. For $log m$ tending to infinity use $theta C>1-theta$. In either case $theta(log m-z)-log m>=c_3 L$ eventually with $c_3>0$. The penalty dominates @potential, a contradiction.

With bounded parameters and $m$ bounded away from zero, take a convergent subsequence. Fatou's lemma on the expanding window gives the penalty in @psi. The resulting uniform upper bound is $Psi_*+o(1)$. More generally, for a fixed limiting multiplier $omega>0$ on the penalty the bound is $Psi_omega^*+o(1)$, where $K$ is replaced by $omega K$. Rescaling $m$ by $l$ and shifting $z$ by $-C log l$ gives
$ Psi_omega^*=l Psi_*, quad l^(theta C-(1-theta))=omega^(-1). $ <omega>
Summing over the at most $M_d (a)$ disjoint modes in @retain proves the classical upper bound. Section 3 gives the reverse inequality.


= A kernel bound on steering weights

The quantum converse requires a bound which survives small errors in the receiver's tests. Work on the unit sphere with normalized measure. Take $theta'<theta_0$ close to $theta_0$. For each direction $u$ let $D_u$ be the cap about $u$ of radius $theta'+epsilon$ and area $F$. Put $L(u,v)=|D_u inter D_v|$. This is a Gram kernel of indicator functions and $L-F^2$ is positive semidefinite by centring.

For angular separation $phi>=2theta'$ we claim
$ L(u,v)<= Delta=C_1 epsilon^(d/2). $
Indeed a point $z$ in both caps has inner product at least $cos(theta'+epsilon)/cos(phi/2)>=1-O(epsilon)$ with the unit bisector $m$. Its component along the normalized difference $n$ satisfies
$ |n dot z|<=(cos(phi/2)m dot z-cos(theta'+epsilon))/sin(phi/2)=O(epsilon). $
The intersection is empty for antipodal centres. In the tangent chart at $m$, one coordinate thus has width $O(epsilon)$ and the other $d-2$ coordinates have width $O(sqrt(epsilon))$. The Jacobian is bounded and the constants are uniform near $theta_0$.

The kernel $L-Delta$ has diagonal $f_1=F-Delta$, constant part $f_0=F^2-Delta>0$ and a positive semidefinite remainder. At $theta'=theta_0$ the area gain $F-f_d$ is positive to first order in $epsilon$. Since $d>2$, we can fix $epsilon$ small and then $theta'<theta_0$ close enough that
$ U_d=f_1/f_0 < 1/f_d. $ <ratio>

#th[Lemma 3][Suppose $0<=tau_i<=rho'$ where $tr rho'=1+o(1)$. Set $w_i=tr tau_i$ and $G_(i j)=tr(sqrt(tau_i)sqrt(tau_j))$. If directions $e_i$ satisfy
$ sum_(i!=j, ∠(e_i,e_j)<2theta') G_(i j)=o(1), $
then $sum_i w_i<=U_d+o(1)$.]

#proof The entries of the Gram matrix $G$ are nonnegative and its diagonal is $w_i$. Operator monotonicity of the square root gives $tr(sqrt(tau_i)sqrt(rho'))>=w_i$. Cauchy–Schwarz and the nonnegative pairing of two positive semidefinite matrices now give
$ f_0 (sum_i w_i)^2/(tr rho') <= f_0 sum_(i,j) G_(i j)
<= sum_(i,j) (L(e_i,e_j)-Delta) G_(i j) <= f_1 sum_i w_i+o(1). $
In the last step we dropped all nonpositive terms outside the indicated pairs. The positive root of the quadratic gives the assertion. #qed

= The unrestricted quantum converse

We construct the operators in Lemma 3 from the strategy itself. Two estimates must hold at once. These operators must control the sender's choices at every retained source bin, and their mutual overlaps must be detectable by tests on the actual rare signals. We use a common enlargement of the reference state to obtain the first property and the parallel sum of positive operators to obtain the second.

== Sectors, bins and conditional states

Fix $0<delta_0<1$ and $omega=1-delta_0$. On the bounded region of scaled signals $U/R$ in $G$, take a grid of cubes so small that one open ball of scaled observations lies strictly within distance one of every point of a cube. Remove a narrow strip on both sides of each grid plane. The surviving cores have a fixed positive separation. Averaging over a shift by one period in each coordinate, the fraction lost at any point is at most $delta_0$ if the strips are sufficiently narrow. Apply this average to the positive measure on scaled signals obtained by weighting the law on $G$ by the effort gain. Some shift preserves at least the fraction $omega$ of this gain. The number of cores is bounded independently of the policy and of $t$.

Write $F_"ret"$ for the surviving effort gain, $T_"ret"$ for any portion of the surviving tracking cost and $C_"ret"$ for a portion of the central term in @retain, including its factor $1-o(1)$. Multiplying @retain by $omega$ yields
$ omega (J_0-J)<=F_"ret"-omega(T_"ret"+C_"ret")+o(t P). $ <rotate>
The shift is now fixed. We need no measurable selection of tests or projections as the grid varies.

For two distinct cores and two directions separated by less than $2theta'$, the midpoint of the leading centres lies strictly inside both unit balls, uniformly by $theta'<theta_0$. The centres also have a positive lower separation. Fix $beta_0>0$ so that on suitable observation balls within a sector and at such midpoints all relevant likelihoods are at least $t^(1-beta_0+o(1))$. Take
$ 0<1000(d+1)zeta<beta_0, quad k=10(d+1)zeta, quad gamma=t^k. $

Bin physical signals in cubes of side $t^zeta$ within each sector. Trim the part within $t^(2zeta)$ of the boundaries. Averaging over grid shifts gives a shift losing $O(q t^zeta)$ mass, hence $o(t P)$ in positive gain by @mass. Denote the remaining cell centres by $h_i=H_i e_i$, where $H_i=a R+o(R)$. Their directions differ negligibly from the corresponding cores, so the strict likelihood and separation margins persist. In cell $i$ bin the physical projection $e_i dot X$ into intervals of width $t^zeta$. Use only intervals meeting the retained source range. Omit intervals of full Gaussian probability $p_(i j)<P t^k$. The number of cell–interval pairs is bounded by a polynomial in $R$ times $t^(-(d+1)zeta)$, so the omitted gain is $o(t P)$.

Let $rho$ be the receiver's reduced state. At source $x$ write $sigma_(x i)$ for the unnormalized state induced by the sender's retained outcomes in cell $i$, taking zero for omissions. These outcomes depend only on the source and the sender's measurement. Define
$ B_(i j)=E[sigma_(X i) ∣ e_i dot X in "interval " j], quad
A_i=sum_j p_(i j) B_(i j). $
Then $0<=B_(i j)<=rho$ and $sum_i tr A_i<=q$. In the effort term replacing the signal by its centre and the source projection by its bin mean costs $O(t R t^zeta q)=o(t P)$ in total.

== Orthogonal projections and a common bound

By @coarse and the likelihood lower bound, some observation in the common ball of each sector has static tracking error on its retained signals at most $q t^(beta_0+o(1))$. Coarsen that measurement to the output cubes and a remainder. Dilate these effects to projections $P_i$, orthogonal within each sector. Use a common embedding of the state space. The map taking a vector to the list of square roots of the effects applied to it is an isometry. After padding the lists, each such map is a unitary times the same inclusion. Conjugate each family of coordinate projections back by its unitary, leaving all embedded states fixed.

The buffer forces squared error at least $t^(4zeta)$ on a wrong cube. Write $A'_i=P_i A_i P_i$, $B'_(i j)=P_i B_(i j) P_i$ and $L_(i j)=(id-P_i)B_(i j)(id-P_i)$. By @mass and the choice of $k$,
$ ell_i:=tr((id-P_i)A_i)<=q t^(beta_0-4zeta+o(1)) <= P gamma^10. $ <leak>
The loss of trace in the effort comparison thus costs at most $O(t R^2 P gamma^9)=o(t P)$ since there are at most $1/gamma$ cells. Each retained interval has probability at least $P gamma$, whence $sum_j tr L_(i j)<=gamma^9$.
The two-term square inequality gives a single bound for every projected row,
$ B'_(i j)<=(1+gamma) B_(i j)+(1+1/gamma)L_(i j)<=rho', $
$ rho'=(1+gamma)rho+(1+1/gamma)sum_(i,j)L_(i j). $
In particular $rho'>=rho$ and $tr(rho'-rho)<=3gamma$.

For a positive matrix $A$ and subspace $S$ write $A[S]$ for the largest positive matrix dominated by $A$ and supported on $S$. Its quadratic form on $v in S$ is the infimum of $⟨v+z,A(v+z)⟩$ over $z in S^bot$. This is the squared distance of $sqrt(A)v$ from $sqrt(A)S^bot$, proving existence and maximality also in the singular case. Put
$ rho'_i=rho'["ran "P_i], quad C_i=sum_j B'_(i j), quad D_i=rho'_i [supp C_i]. $
Discard zero $C_i$. Every row is dominated by both $D_i$ and $C_i$. Both are strictly positive on the support of $C_i$ since $C_i$ is a finite sum of such rows. On that support set
$ tau_i=(D_i^(-1)+gamma C_i^(-1))^(-1), quad w_i=tr tau_i. $
Extending by zero gives
$ tau_i<=rho'_i, quad tau_i<= A'_i/(gamma P t^k), quad B'_(i j)<=(1+gamma)tau_i. $ <caps>
The middle inequality uses $tau_i<=C_i/gamma$. For the last one the parallel sum of $D_i$ and $C_i/gamma$ has quadratic form at $v$ equal to the infimum over $x+y=v$ of the sum of the two quadratic forms at $x,y$. Completing the square proves this identity. Replacing the two matrices by $B'_(i j)$ and $B'_(i j)/gamma$ gives the lower bound $B'_(i j)/(1+gamma)$, including singular rows.


== Testing conflicts

Consider $i!=j$ at angular separation below $2theta'$. Within a sector the supports are orthogonal. Across sectors choose an observation in the midpoint ball as above. Disjoint output neighbourhoods of radii proportional to $R$ distinguish the two cells. By @coarse the resulting effect $F$ satisfies $tr(A_i(id-F)),tr(A_j F)<=P gamma^10$. The square inequality gives $A'_i<=2A_i+2(id-P_i)A_i(id-P_i)$, so by @leak the projected errors are each at most $4P gamma^10$. Thus @caps yields
$ tr(tau_i (id-F))+tr(tau_j F)<=8 gamma^8. $
Insert $F+(id-F)$ between the square roots of $tau_i$ and $tau_j$. The Hilbert–Schmidt inequality $norm(A B)_1<=norm(A)_2 norm(B)_2$ on each summand gives $norm(sqrt(tau_i)sqrt(tau_j))_1=O(gamma^4)$ since the traces are bounded. The sum over at most $gamma^(-2)$ ordered pairs is $O(gamma^2)$. This controls the Gram entries in Lemma 3 uniformly in the grid shift and the Hilbert space dimension. For $d>=3$ we obtain
$ sum_i w_i<=U_d+o(1). $ <weight>

== Allocation of the actual tracking cost

Use the windows $W_i$ of Section 5. Choose $e$ sufficiently small that distinct cores have disjoint windows. Within each sector windows may overlap. Project the receiver output radially onto the ball of radius $B_1=(a+2)R$ about zero, containing all retained signals and their centres. Both distances, to zero and to each retained signal, can only decrease. Write $F_j (y)$ for the first moment operators of the resulting coordinates. Second moments dominate the squares of first moments by dilation. Put
$ Z_i=P_i (sum_j (e_i)_j F_j) P_i. $
At a fixed $y$ sum only over windows containing it. Orthogonality within the sector gives
$ tr(rho' sum_j F_j^2) >= sum_i tr(rho'_i sum_j (P_i F_j P_i)^2) >= sum_i tr(tau_i Z_i^2). $
Indeed split the output rows in $tr(F_j rho' F_j)$ by the projections, discard unused rows and use $rho'>=rho'_i$ on the corresponding summand. The second step follows by Cauchy–Schwarz for the unit vector $e_i$ and @caps. Replacing $rho$ by $rho'$ costs at most $O(t^k R^2)$ times the Gaussian mass of the annulus in @central. Since $c^2=1+alpha$, this is $o(t P)$ for sufficiently small $e$. Thus @central pays for the sum of these compressed squares, weighted by $phi_d (y)$, up to a factor $1-o(1)$ and additive error $o(t P)$.

In $W_i$ the true likelihood is at least $(1-o(1))phi_d (y-h_i)$ since $norm(U-h_i)<=b_1=O(t^zeta)$. For the clipped output $V'$ we have $(e_i dot V'-H_i)^2<=norm(U-V)^2+4B_1 b_1$ by comparing squared distances to $U$ and $h_i$. Each shifted Gaussian gives its window mass at most $t^(1-zeta/2)$ for small fixed $e$ since $a-c=1$. The integrated error is therefore $o(t P)$ by @mass. To compress the squared error, use the second moment inequality and
$ A'_i<=(1+gamma)A_i+(1+1/gamma)(id-P_i)A_i(id-P_i). $
The extra term costs at most $4B_1^2 (1+1/gamma) t^(1-zeta/2) sum_i ell_i=o(t P)$ by @leak. Compression to the range of $P_i$ decreases the square as a quadratic form there. Thus, up to a common factor tending to one and an $o(t P)$ error, the true tracking cost pays the sum of the integrals on $W_i$ of
$ phi_d (y-h_i) tr(A'_i (Z_i-H_i id)^2). $

== Scalar comparison for each cell

Fix a cell and suppress $i$. Put $T=(1+gamma)tau$, $s=tr T$, and order its source bins by decreasing $b_j=tr B'_j$. Then $s>=b_1>=dots.h>=b_n>=0$. At an observation $y$ put $x=phi_d(y)$, $r=phi_d(y-h)$ and define
$ D(m)=H^2 (x m r)/(x+m r), quad M_j=sum_(l<=j)p_l, quad d_j=D(M_j)-D(M_(j-1)), $
where $M_0=0$. For any subset $A$ of the bins, concavity and $D(0)=0$ give $sum_(j in A)d_j<=D(sum_(j in A)p_j)$: the increments can only increase when the intervening omitted bins are removed. Taking the subset on which the summand below is positive and completing the square yields, for every real $v$,
$ sum_j [d_j-p_j r (v-H)^2]_+ <= x v^2. $
Apply functional calculus to $Z$ and pair the resulting positive parts with $T$. Since $0<=B'_j<=T$ by @caps, replacing $T$ by $B'_j$ in term $j$ and then dropping the positive part gives
$ sum_j b_j d_j <= x tr(T Z^2)+r tr(A' (Z-H id)^2). $
Only the left side needs to be integrated as a lower bound. No commutation of the states with $Z$ is assumed.

Let $E_j$ be the integral of the potential $t(2 X dot h-H^2)$ over the full source bin. The actual effort of the cell is $sum_j b_j E_j$ up to the bin and projection errors already bounded in total. For the first $j$ bins the charges telescope to $D(M_j)$. This is exactly the completed-square penalty for the deterministic union of these bins. Its orthogonal Gaussian factor integrates to $1-o(1)$ on the window. Each such union has mass $m P$ with $m<=exp(o(R^2))$ since its projection is at least $sigma b R-o(R)$. Thus @potential and @omega bound every initial sum of the net gains $E_j-omega(1-o(1))integral_(W) d_j dif y$ by $t P (Psi_omega^*+o(1))$, uniformly by Section 5. The small common loss includes the factor $(1+gamma)^(-1)$ in the central term. Multiplying the initial sums by $b_j-b_(j+1)$ with $b_(n+1)=0$ and adding bounds the contribution of the cell by
$ s t P (Psi_omega^*+o(1)). $
This argument also covers zero trace and arbitrarily many bins.

Finally $sum_i s_i<=(1+gamma)(U_d+o(1))$ by @weight. Thus @rotate yields
$ limsup_(t arrow.b 0) g_qu <= (Psi_omega^*)/(omega Psi_*) U_d. $
Letting $delta_0$ decrease to zero after taking the small-$t$ limit proves the quantum bound by @omega. Together with @ratio and Sections 3 and 5 this completes Theorem 2. #qed

= The planar coefficient

#th[Theorem 4][For $d=2$ one has
$ lim_(t arrow.b 0) g_qu=M_2 (a)=floor(pi/theta_0). $
In particular $J_ns<J_qu$ for all sufficiently small positive $t$ whenever $pi/theta_0$ is nonintegral.]

The test and allocation arguments of Section 7 hold without change in dimension two for any fixed $theta'<theta_0$. We replace the use of Lemma 3 by a bound for arcs. We first show that the small pairwise errors from the tests can be removed at small cost.

== Repairing almost orthogonal states

Suppose $0<=tau_i<=rho'$ on a finite-dimensional Hilbert space, with some unordered pairs declared forbidden. Write
$ epsilon=sum_(i,j " forbidden, ordered") norm(sqrt(tau_i)sqrt(tau_j))_1. $
There are enlarged positive matrices $tilde(tau)_i<=tilde(rho)$ with orthogonal supports on forbidden pairs, $tr tilde(tau)_i>=tr tau_i$, and, for every $kappa>0$,
$ tr tilde(rho)<=(1+kappa)tr rho'+(1+1/kappa)epsilon. $ <repair>

To prove this, form a block column family $U_i=sqrt(tau_i)$. For each forbidden pair $i<j$ set $X=U_i^* U_j$ and choose a singular value decomposition $X=L D R^*$. On the two corresponding blocks put the positive matrix
$ mat(L; -R) D mat(L^*, -R^*) =
mat(L D L^*, -X; -X^*, R D R^*). $
Extend by zeros to the other blocks and sum over unordered pairs to obtain $C>=0$. The off-diagonal blocks cancel exactly the forbidden entries of the Gram matrix of the $U_i$. The trace of $C$ equals $epsilon$. Write $R_i$ for the block columns of $sqrt(C)$ and set
$ W_i=mat(U_i; R_i), quad tilde(tau)_i=W_i W_i^*, $
$ tilde(rho)=(1+kappa)rho' ⊕ (1+1/kappa)sum_i R_i R_i^*. $
The columns for forbidden pairs have orthogonal ranges and no individual trace decreases. The two-term square inequality applied to $U_i^* x+R_i^* y$ proves domination. Taking traces proves @repair. In particular $epsilon=o(1)$ and $tr rho'=1+o(1)$ allow $tr tilde(rho)=1+o(1)$ by taking $kappa$ to zero sufficiently slowly.

For Section 7 declare pairs at angular distance less than $2theta'$ forbidden. The trace norm sum in Section 7.3 is $O(gamma^2)$. Taking $kappa=gamma$ in @repair gives a common bound of trace $1+O(gamma)$, uniformly in the dimension.

== An exact bound for arcs

Associate to each direction an open arc of angular radius $theta'$. Forbidden pairs are exactly intersecting arcs. Write $r$ for the maximum number of disjoint arcs in this finite family. For a fixed arc $i$ the arcs disjoint from it lie in a complementary interval and can be partitioned into at most $r-1$ cliques of mutually intersecting arcs. To see this, cut the circle inside arc $i$. Among the remaining intervals take one with earliest right endpoint and group it with all intervals meeting it. All these intervals have a common point just before that endpoint. Repeat after deletion. The selected earliest-ending intervals are disjoint, and arc $i$ can be added to them.

Let $P_i$ project onto the support of $tilde(tau)_i$ and put $S=sum_i P_i$. Intersecting arcs have orthogonal projections. Each clique therefore contributes at most the identity, so $P_i S P_i<=r P_i$. Work on the support of $S$. For a unit vector $v$ in the range of $P_i$, scalar Jensen applied to the spectral measure of $S$ gives
$ ⟨v,S^(-1/2)v⟩>=⟨v,S v⟩^(-1/2)>=r^(-1/2). $
Consequently $Y_i=r S^(-1/2) P_i S^(-1/2)$ satisfies $P_i Y_i P_i>=P_i$ by squaring the positive compression. As $sum_i Y_i<=r id$, we have
$ sum_i tr tau_i<=sum_i tr tilde(tau)_i<=sum_i tr(tilde(tau)_i Y_i)<=r tr tilde(rho). $

Summing consecutive angular gaps gives $r<=floor(pi/theta')$, and equally spaced points attain the corresponding spherical code number at $theta_0$. Choose $theta'$ just below $theta_0$ with the same floor, also when $pi/theta_0$ is an integer. The preceding bound replaces @weight with $M_2 (a)+o(1)$. Sections 7.4 and 7.5 now give the upper bound, and the classical construction gives the lower one. For the strict assertion put $N=floor(pi/theta_0)$. If $N<pi/theta_0$, take an integer $m$ so large that $(N m+1)theta_0<m pi$. Give each of $N m+1$ equally spaced directions weight $1/m$. Any open unit ball meets the radius-$a$ circle in at most an arc of angle $2theta_0$, containing at most $m$ of these points. Section 3 therefore gives nonsignalling gain at least $N+1/m$ in the limit inferior. #qed


= Scope of the result

The strict comparison is obtained with fixed source variance and decreasing effort weight. Both the classical and nonsignalling constructions use finitely many directions at any fixed approximation accuracy. The quantum upper bound allows the dimension to grow with the strategy. The argument leaves open the exact optimal quantum coefficient and the possibility of quantum advantage for a single scalar Gaussian source.

#refs[
[1] H. S. Witsenhausen. #link("https://doi.org/10.1137/0306011")[A counterexample in stochastic optimum control]. _SIAM Journal on Control_ *6* (1968), 131–147.

[2] D. Nguyen Truong, M. McKague and S. Wehner. #link("https://arxiv.org/abs/1307.1569")[Entanglement improves classical control]. arXiv:1307.1569 (2013).

[3] D. Ganz. #link("https://hexagonmath.org/pdf/2612.02440v1")[Optimal strategies and exact costs in Witsenhausen’s counterexample]. Preprint (2026), Section 8, Theorem 8.1.

[4] O. R. Musin. #link("https://annals.math.princeton.edu/2008/168-1/p01")[The kissing number in four dimensions]. _Annals of Mathematics_ *168* (2008), 1–32.

[5] C. Bachoc and F. Vallentin. #link("https://arxiv.org/abs/math/0608426")[New upper bounds for kissing numbers from semidefinite programming]. arXiv:math/0608426 (2007).
]
