#import "style.typ": *
#show: paper.with("10.5281/zenodo.25658913", "The Schrijver–Seymour inequality for matroid bases", "The Schrijver–Seymour inequality in rank three and bounds in arbitrary rank", [
We prove the full stabilizer bound for list-weighted bases of finite matroids of rank at most three over any abelian group. In arbitrary rank, a failure over a finite group forces two disjoint cosets and at least one further point in the quotient by the stabilizer. This yields a lower bound in terms of the smallest possible torsion order. For a single weight per element the full inequality follows in corank at most six, or at most twelve in the absence of involutions. We also give criteria for avoiding forbidden sums and packing disjoint bases with prescribed sums. The proofs have been formalized in Lean.
])

= Main results

Let $M$ be a matroid of rank $r$ on a finite set $E$. Assign to every $e in E$ a finite nonempty list $W(e)$ in an abelian group $G$. Let $S$ be the set of attainable basis sums and $H$ its stabilizer,
$ S=union.big_(B " basis of " M) {sum_(e in B) w_e : w_e in W(e)}, quad H={h in G:S+h=S}. $ <sums>
For $K<=G$ and $C in G\/K$, let $E_C={e in E:W(e) inter C != emptyset}$. Put
$ m(K)=sum_(C in G\/K) r_M (E_C), quad d(K)=m(K)-r. $ <ranks>
A single element may belong to several classes. Only finitely many contribute, and $d(K)>=0$ since the classes cover $E$. Write $Q=G\/H$, $T$ for the image of $S$ in $Q$, and $t=|T|$. Then $H$ is finite, $|S|=|H|t$, and $T$ is aperiodic, meaning that its stabilizer is trivial.

#th[Theorem A. Rank three][If $r<=3$, then
$ |S| >= |H|(1+d(H)). $ <main>
For finite $G$ the same bound holds even when some lists are empty.]

For singleton lists, @main is the Schrijver–Seymour inequality #box[\[1\]]. We use the list formulation of DeVos, Goddyn and Mohar #box[\[2\]]. In any rank, a failure of @main forces the following configuration.

#th[Theorem B. Structure of a failure][Suppose $G$ is finite and $t<1+d(H)$. There are incomparable subgroups $X,J<=Q$, a subgroup $R<=L=X+J$ with $1<|X|<=|R|$, and disjoint cosets $a+L$ and $b+R$ whose union is a proper subset of $T$.]

#th[Theorem C. Arbitrary rank][Let $p>=2$ be an integer. If multiplication by $(p-1)!$ is injective on $Q$, then
$ t>=min{1+d(H), p(p+1)+1}. $ <gap>
It suffices to assume injectivity on $G$. For nontrivial finite $Q$ one may take $p$ to be the smallest prime divisor of $|Q|$.]

Taking $p=2$ gives the full bound whenever $t<=6$ or $d(H)<=6$. With single weights $d(H)$ is at most the corank. For torsion-free $G$, arbitrarily large $p$ are available, giving @main in every rank.

*Proof strategy.* The rank-three proof compares defects at intersections and sums of subgroups. Equality forces a loss of rank on a separate coset for each of several local periods. Counting these losses yields Theorem A over finite groups. Contraction then reduces any remaining failure to a configuration with only nontrivial local periods, from which Theorems B and C follow.

#pagebreak()

= Saturation and local periods

We first work over a finite group. If the elements with nonempty lists span, restriction to them preserves all terms of @main. Otherwise $S$ is empty, $H=G$ and $m(H)<=r-1$, so @main holds. We can hence assume all lists nonempty.

Project the lists to $Q$. Their new sumset is $T$, and their total fibre rank is $m(H)$. Enlarge the projected lists maximally while keeping this sumset fixed. Fibre ranks can only increase. Throughout Sections 2–5 we write $G,W,S$ for the resulting _saturated_ system in the quotient. Write $F_x={e:x in W(e)}$ and $R(x)=r_M (F_x)$. Failure of @main now gives
$ "stab"(S)={0}, quad sum_(x in G) R(x)>=|S|+r. $ <bad>

For a nonloop $e$, let $U_e$ be the sums through $e$, let $T_e$ be the basis sumset of the contraction $M slash e$, and put $J_e="stab"(W(e))$. Thus $U_e=W(e)+T_e$. We call the subgroups $J_e$ _actual_.

#th[Lemma 1][Each $F_x$ is a flat and $J_e="stab"(U_e)$. If $A$ is a subgroup not contained in $J_e$, some $z in U_e$ satisfies $z+A subset.not.eq S$.]

#proof If $e$ lies in the closure of $F_x$, any basis through $e$ using a proposed new label $x$ there admits a substitution. Some member of $F_x$ lies outside the closure of the remaining basis elements and can replace $e$ without changing the sum. Saturation gives $e in F_x$. Next, if $U_e+A subset.eq S$, enlarging $W(e)$ to $W(e)+A$ creates no new sum. Hence $A<=J_e$. Taking $A="stab"(U_e)$ proves one inclusion, and $U_e=W(e)+T_e$ gives the other. #qed

We refer to the last assertion as the crossing property. Parallel nonloops have identical lists. A sum realized on a fixed basis can be translated by the sum of its elements’ periods. Thus the actual subgroups have trivial intersection whenever the rank is positive.

== The rank-three defect

For Theorem A, the empty basis settles rank zero and the union of the lists of nonloops settles rank one. In rank two, merge parallel classes by taking unions of their lists and discard loops. This preserves all fibre ranks and sums. The resulting uniform matroid has a realization by distinct rational directions, so the characteristic-zero theorem #box[\[3\]] applies. We may now assume $r=3$. Until the end of the rank-three proof, $P,Q$ denote subgroups and $p,q$ their orders.

For $A<=G$ of order $a$ set
$ C_A={x:x+A subset.eq S}, quad R_A (x)=max_(u in A) R(x+u), quad D(A)=sum_x R_A (x)-|C_A|. $ <defect>
Both terms in $D(A)$ are divisible by $a$, and $D(A)>=3$ by @bad. Thus $D(A)>=a$.

#th[Lemma 2][For each actual $J=J_e$, of order $j$, we have $D(J)<=2j$. If equality holds, $U_e=C_J$ and for every $x$, with $Y=union.big_(t in x+J)F_t$,
$ R_J (x) = r_(M slash e) (Y) + bold(1)_[e in Y]. $ <ceiling>]

#proof Denote the right side of @ceiling by $A_e (x)$. If $e in Y$, this is $r_M (Y)$. Otherwise every fine flat in the coset omits $e$, so contracting $e$ preserves the rank of each such flat. In either case $A_e>=R_J$ pointwise.

Put bars over images in $G\/J$. The sum $overline(W(e))+overline(T_e)$ is aperiodic, hence both summands are aperiodic. Kneser’s inequality gives $|overline(U_e)|>=|overline(W(e))|+|overline(T_e)|-1$. By rank two on $M slash e$, the sum of the contracted fibre ranks in this quotient is at most $|overline(T_e)|+1$. Adding the indicators and lifting gives
$ sum_x R_J (x) <= sum_x A_e (x) <= |U_e|+2j <= |C_J|+2j. $
Equality forces the asserted identities. #qed

#pagebreak()

= Intersections and sums of subgroups

Write $I=A inter B$ and $K=A+B$. Lower-case letters denote orders, so $i k=a b$.

#th[Lemma 3][The defect satisfies the weighted inequality
$ i D(K)+a D(I) <= i D(A)+a D(B). $ <meet>]

#proof Let $f_A$ be the maximum of $f$ on each $A$-coset. For each such coset choose a $B$-coset attaining $f_K$ in the same $K$-coset. At the $i$ points of intersection, $f_B=f_K$ and $f_I<=f_A$. Since $f_B>=f_I$ everywhere, summation gives
$ i sum_x (f_K-f_A)(x) <= a sum_x (f_B-f_I)(x). $ <compare>
Apply this to $R$ and $1_(G without S)$. The latter has maximum $1_(G without C_A)$ on $A$-cosets. Add the inequalities and cancel the constant terms. #qed

Call $A$ _low_ if $D(A)=a$ and _narrow_ if $D(A)<=2a$. Actual subgroups are narrow. We use three consequences of @meet.
+ If $B$ is low, $i D(K)>=i k=a b$, so $a D(I)<=i D(A)$. Thus intersecting with a low subgroup preserves both properties.
+ If $A,B$ are narrow and $K$ is not low, divisibility gives $D(K)>=2k$. Hence $I$ is narrow.
+ If $B$ is low, $A$ is narrow and $B$ is not contained in $A$, then $K$ is low. Otherwise @meet gives $D(I)<=2i-b<=0$, since $I$ is proper in $B$.

Choose an inclusion-minimal narrow $P$. It is nontrivial by @bad. Some actual $J$ omits a member of $P$. The second observation forces $P+J$ to be low. Thus a least low subgroup $L$ exists by intersection. Every minimal narrow $P$ lies in $L$, since $P inter L$ is narrow. Any distinct minimal narrow $P,Q$ satisfy
$ P+Q=L, $ <join>
since their intersection cannot be narrow. A minimal narrow subgroup contained in $J$ is such a partner. Hence $P<L$.

An actual $J$ not containing $L$ contains exactly one minimal narrow subgroup, by @join. Call this its _type_. Each nonzero element of $L$ is missed by some actual subgroup and hence by its type. At least two types are therefore realized.

== Equality along a crossing

#th[Lemma 4][If $J=J_e$ does not contain $L$, then $D(J)=2j$, and
$ R_(J+L)=R_L, quad A_e (x)=R_J (x)<=R_L (x). $ <flatbound>]

#proof Put $I=J inter L$ and $K=J+L$. Then $K$ is low and $I<L$ is narrow but cannot be low. Thus $D(I)=2i$. By @meet,
$ i k + 2j i <= i D(J)+j l <= 2i j + j l. $
Since $i k=j l$, $D(J)=2j$ and equality holds in both uses of @compare. For $1_(G without S)$ this gives
$ i |C_J without C_K| = j |C_I without C_L|. $ <identity>

Each $J$-coset in $C_J without C_K$ contains a point outside $C_L$, since otherwise adding $L$ gives a full $K$-coset. Its entire $I$-coset lies in $C_I without C_L$. By @identity each such $J$-coset therefore meets $C_I without C_L$ in exactly $i$ points.

Take $z in C_J without C_L$ by the crossing property. In $z+J$ the points outside $C_L$ are exactly $z+I$. Consequently every point of $(z+K) without (z+L)$ lies in $C_L without C_K$. Both $K$ and $L$ are low, so
$ k-l=D(K)-D(L)=sum_x (R_K (x)-R_L (x)) + |C_L without C_K|. $
The last term alone is at least $k-l$. Hence $R_K=R_L$. Lemma 2 now gives @flatbound. #qed

#pagebreak()

= A rank loss for each realized type

Fix a realized type $P$. Call a nonloop $e$ of type $P$ if $P<=J_e$ and $L$ is not contained in $J_e$. A basis through $e$ contributing a sum outside $C_L$ consists entirely of elements of type $P$. For if another member $d$ has $L<=J_d$, the contribution contains the entire $L$-coset. If $P$ is not contained in $J_d$, the second rule after Lemma 3 makes $P+J_d$ low by minimality of $P$. Hence $L<=P+J_d$, with the same consequence.

By the crossing property every realized type therefore contains a basis. Moreover, it contains one with chosen weights $x,y,z$ such that $x+y+z in S without C_L$. The first fact will restrict the possible fibre ranks on a coset. The second will force a loss of rank.

== Pure cosets

Call an $L$-coset _pure for_ $P$ if every nonloop with a label in it is of type $P$. We refer to $L$-cosets as rows. On a pure row the fibres are constant on $P$-cosets, since all lists of its nonloops have period $P$ and loops have every label.

#th[Lemma 5][For every realized $P$ there is a point $a$ such that, throughout $O_P=a+P$,
$ R_P < R_L, quad R_Q=R_L " for every other realized type " Q. $ <dip>]

#proof It suffices to find a pure coset with some $R(a)<R_L (a)$. Purity then gives $R_P=R(a)$ on $a+P$. By @join each $Q$-coset in the row meets a $P$-coset attaining the maximum. Suppose instead that every pure row has constant rank.

Choose a basis $a_1,a_2,a_3$ of type $P$ with weights $x_1,x_2,x_3$ whose sum lies outside $C_L$. Write $B_i=x_i+L$. The list of $a_i$ cannot contain all of $B_i$, since varying that label would fill the sum coset.

*At least two rows are pure.* Otherwise, after relabeling, there are nonloops $u,v$ outside the type with labels in $B_1,B_2$, respectively. Neither is parallel to $a_3$, since parallel lists agree. At least one of
$ (u,a_2,a_3), quad (a_1,v,a_3), quad (u,v,a_3) $
is a basis. Indeed if the first two fail, then in the contraction by $a_3$ the nonloops $u,v$ are parallel to $a_2,a_1$, respectively, so the last succeeds. Each such basis has a sum in the original sum coset. It contains $a_3$ and a member outside its type, so it fills that coset by the preceding argument. This contradicts the choice of the sum.

*Every pure row among the three has rank at least two.* It has positive constant rank. If the rank is one, take $x=x_i$ and $y in B_i without W(a_i)$. The union $F_x union F_y$ has rank at least two, since $F_y$ is a flat omitting $a_i$. Choose another realized type $Q$ and a basis of that type. For each member $e$, some $y' in y+P$ belongs to $x+J_e$ by @join. Purity gives $F_(y')=F_y$. By @flatbound the adjusted ceiling at $x$ is at most one. Thus the union of the fibres on $x+J_e$ has rank at most two, and must span $e$ since its contraction has rank at most one. Its rank-two subset $F_x union F_y$ therefore spans $e$ as well. This puts the entire other basis in one rank-two flat, an impossibility.

*Finishing Lemma 5.* Take $B_1,B_2$ pure. We may choose the label $z$ of $a_3$ in $B_3$ so that $R(z)>=2$. If $B_3$ is pure this was just proved. Otherwise a nonloop $u$ outside the type has a label $t in B_3$. We have $L<=P+J_u$, and hence $(x_3+P) inter (t+J_u)$ contains a label of both $a_3$ and $u$. These two elements are independent since their lists differ.

If $R(z)=2$, then some $a_i$, $i in {1,2}$, lies outside the flat $F_z$. Fix its label $x_i$. If $R(z)=3$, either index will do. In both cases $F_(x_i) union F_z$ spans. To realize any target in the sum coset, balance the remaining label in the other pure row. All three fibres have rank at least two and their union has rank three. Rado’s independent transversal theorem gives a basis with these labels. This fills the sum coset and proves Lemma 5. #qed

#pagebreak()

= Counting the losses

Let $1_A$ denote the indicator of a set and $norm(f)=sum_x f(x)$ for a nonnegative function. Set
$ Z=R_L-R+1_(S without C_L), quad Z_P=R_L-R_P+1_(C_P without C_L). $
The function $Z_P$ is $P$-invariant and $0<=Z_P<=Z$. By @bad, the definition of $D$, and the fact that $P$ is narrow and proper in the least low group,
$ norm(Z) <= l-3, quad norm(Z_P)=D(L)-D(P)=l-2p. $ <mass>
Choose one orbit $O_P$ as in Lemma 5 for each type. Then $1_(O_P)<=Z_P$. For distinct $P,Q$ we have
$ O_P inter O_Q=emptyset, quad 1_(O_P)+Z_Q<=Z. $ <separate>
On $O_P$ we have $R_Q=R_L>R_P>=R$. Also $l>=4p$. Indeed $C_P without C_L$ contains a full $P$-coset from a basis of type $P$, and $R_L-R_P$ contributes at least $p$ independently. Thus $norm(Z_P)>=2p$.

Choose $P$ with smallest order. If two other types $Q,T$ exist, @separate gives $Z_P+1_(O_Q)+1_(O_T)<=Z$. Summing gives $l-2p+q+|T|<=l-3$, contradicting minimality. Exactly two types remain, say $P,Q$. Their intersection is trivial because every nonzero member of $L$ is missed by some type. Hence $l=p q$ by @join, and $p,q>=4$.

*The last two types.* Remove one unit on each of the two orbits by putting
$ f=Z_P-1_(O_P), quad g=Z_Q-1_(O_Q). $
These are nonnegative integer functions, invariant under $P,Q$ respectively, of masses $p(q-3)$ and $q(p-3)$. We claim that
$ Z_P+Z_Q <= Z+f g. $ <product>
Outside the two orbits, $Z$ dominates each of the two terms on the left. Their minimum is bounded by their product. On $O_P$ we have $Z>=1+Z_Q$ by @separate, and $Z>=Z_P$. Thus the excess is at most $min(Z_P-1,Z_Q)<=f g$. The other orbit is symmetric.

On each $L$-coset the decomposition $L=P+Q$ is direct. In the resulting array $f$ is constant on rows and $g$ on columns. Hence the sum of their product on that coset equals the product of their sums divided by $p q$. Summing over the cosets and using nonnegativity gives
$ norm(f g) <= (norm(f) dot norm(g))/(p q) = (q-3)(p-3). $
Combining @mass and @product now yields
$ 2p q-2p-2q <= p q-3+(q-3)(p-3). $
This simplifies to $p+q<=6$, whereas each is at least four. The contradiction completes the proof of Theorem A over finite groups. #qed

= Contraction in arbitrary rank

Return to arbitrary rank over finite $G$, with $Q=G\/H$ and $T=S\/H$.

#th[Lemma 6][If @main fails, there is a saturated system over $Q$ of rank at least four with aperiodic sumset $V$ such that a translate of $V$ lies in $T$ and every nonloop has a nontrivial list period.]

#proof Saturate in $Q$ as in Section 2. If $J_e=0$ for a nonloop, $U_e=W(e)+T_e$ and $T_e$ are aperiodic by Lemma 1. Contracting $e$ changes the total fibre rank from $m$ to $m'=m-|W(e)|$, since each fibre is a flat. By Kneser’s inequality,
$ m' = m-|W(e)| >= |U_e|+r-|W(e)| >= |T_e|+r-1. $
Failure persists at rank $r-1$. Fixing a label at $e$ embeds a translate of $T_e$ in the previous sumset. Repeat after saturation. Theorem A forbids descent below rank four. #qed

#pagebreak()

#set par(leading:.64em, spacing:.79em)
= The obstruction and the torsion bound

#emph[Proof of Theorem B.] Use the witness $V$ of Lemma 6. Choose a nonloop $e$ for which $X=J_e$ has least order. Some nonloop $f$ has period $J=J_f$ not containing $X$, since the actual subgroups have trivial intersection. Minimality of $|X|$ makes $X,J$ incomparable. The elements $e,f$ cannot be parallel by Lemma 1. Extend them to a basis. Varying their labels gives a whole coset $a+L$ in $V$, where $L=X+J$.

As $V$ is aperiodic and $L$ is nontrivial, choose $z in V$ whose $L$-coset is incomplete. Take an element of a basis realizing $z$, with list period $D$. If $D<=L$, take $b=z$ and $R=D$. Then $b+R$ lies in $V$ and is disjoint from $a+L$. If $D$ is not contained in $L$, this element and $e$ have different list periods. A basis through them gives a whole $(D+X)$-coset in $V$. It cannot lie inside $a+L$. Take a point $b$ of it outside $a+L$ and put $R=X$.

In either case $|R|>=|X|>1$ and $R<=L$. Translate the two cosets together into $T$. Their union has every element of $R$ as a period, whereas $T$ is aperiodic. Hence the union misses at least one point of $T$. #qed

Call a set _weak Sidon_ if it contains no four distinct points $a,b,c,d$ with $a+d=b+c$.

#th[Corollary 7][For finite $G$, the full inequality @main holds in any rank if $T$ is weak Sidon or if every proper subgroup of $Q$ is cyclic of prime-power order, allowing exponent zero.]

#proof In Theorem B, take $x in X without J$ and $y in J without X$. Then $a,a+x,a+y,a+x+y$ violate the weak Sidon condition. Also $L$ is proper, since $a+L$ misses $b$. A cyclic group of prime-power order cannot have two incomparable subgroups. #qed

== Passing to arbitrary abelian groups

#emph[Proof of Theorem C.] Put $n=(p-1)!$. For finite $G$, if @main fails then $t>|L|+|X|$ by Theorem B. Every prime divisor of $|Q|$ is at least $p$, since a smaller prime would give a nonzero element killed by $n$. Since $X$ is nontrivial and properly contained in $L$, both $|X|$ and $[L:X]$ are at least $p$. Thus
$ t>= |L|+|X|+1 = ([L:X]+1)|X|+1 >= p(p+1)+1, $
which proves @gap. The proper inclusion $L<Q$ also gives $[Q:L]>=p$, so a failure requires $|Q|>=p^3$.

Now allow arbitrary $G$. If multiplication by $n$ is injective on $G$, it permutes the finite subgroup $H$. Consequently $n x in H$ implies $x in H$. It therefore suffices to assume injectivity on $Q$.

In $Q$ pass to the finitely generated subgroup generated by all projected labels. Retain its finite torsion summand and reduce its free coordinates modulo a sufficiently large prime greater than $n$. Choose the prime to separate all projected labels and all differences in $T-T$. The finite model preserves the fibre ranks and $|T|$. A translation preserving the new sumset lifts pointwise to differences in $T-T$ with the same image. They thus agree and give a period of $T$, necessarily zero. Multiplication by $n$ stays injective, so the finite case gives @gap. Taking $n=1$ in the same reduction completes Theorem A for arbitrary $G$. #qed

#pagebreak()

= Corank, duality and direct sums

The rank sum in @ranks behaves differently for single weights and lists. In the first case the classes partition $E$, giving a rank-independent estimate on the excess.

#th[Corollary 8][For single weights, under the hypothesis of Theorem C, @main holds if $r(M^*)<=p(p+1)$. A counterexample requires $r>=4$, $r(M^*)>=p(p+1)+1$ and $|E|>=p(p+1)+5$.]

#proof Since $m(H)<=|E|$, we have $d(H)<=|E|-r=r(M^*)$. Now apply Theorems A and C. #qed

#block(inset:(x:7pt,y:3pt),width:100%)[
#set text(size:9.8pt)
#table(columns: (1fr,auto,auto,auto), inset: (x:6pt, y:4pt), stroke:none,
  align:(left,center,center,center),
  table.hline(stroke:.55pt+accent),
  table.header([*Weight group*],[*$p$*],[*Corank covered*],[*Minimum $|E|$ for failure*]),
  table.hline(stroke:.35pt+accent),
  [Arbitrary abelian], [2], [up to 6], [11],
  [No elements of order 2], [3], [up to 12], [17],
  [No elements of order 2 or 3], [5], [up to 30], [35],
  table.hline(stroke:.55pt+accent))
]

The rows give sufficient conditions. The third uses injectivity of multiplication by $24$. These bounds do not assert the existence of counterexamples at the indicated sizes.

#th[Corollary 9][For single weights $w:E arrow.r G$ and $min{r(M),r(M^*)}<=3$ one has
$ |S| >= |H| (1+max{d_M (H),d_(M^*) (H)}). $ <dual>]
#proof Complementing bases replaces $S$ by $sum_(e in E) w(e)-S$, with the same stabilizer and size. Apply Theorem A on the smaller side and Corollary 8 on the other side. Both use the same partition into weight classes. #qed

With a single coloop and two labels the primal sumset has size two, while the dual has only the empty basis. Thus the complement identity need not hold for lists.

#th[Corollary 10][The full bound holds for a finite direct sum if each summand satisfies at least one of the following conditions. The choice can vary among summands.
- Its rank is at most three.
- Its labels are singletons and its corank is at most six.
- It has a full-rank column realization over a field of characteristic zero.]

#proof Project all summands by the stabilizer of the total sumset. Each projected component sumset $T_i$ is aperiodic, since a period of any one preserves their sum. Apply Theorem A, Corollary 8 with $p=2$, or the characteristic-zero theorem #box[\[3\]] in this common quotient. Aperiodic addition gives
$ |sum_i T_i| >= 1+sum_i (|T_i|-1) >= 1+sum_i d_(M_i) (H)=1+d_M (H). $ <direct>
The last equality holds because the rank and every quotient fibre rank add under direct sums. #qed

For example, one may take any number of rank-three summands with arbitrary finite nonempty lists and a single summand of corank six with one label per element. Neither the total rank nor the total corank is bounded in this family. The summands may have different stabilizers before projection. Only their images in the common quotient enter @direct.

#pagebreak()

= Forbidden values and prescribed sums
Take $G$ finite. For a forbidden set $F subset.eq G$, let $b_K (F)$ be the number of $K$-cosets entirely contained in $F$. Neither of the following tests requires knowing $H$. Put
$ A_K=1+d(K)-b_K (F), quad B_K=|K|(1+d(K))-|F|. $

#th[Theorem 11][Suppose $max{A_K,B_K}>=u$ for every subgroup $K<=G$, where $u$ is a positive integer. Then $|S without F|>=u$ in either of these cases.
- The full stabilizer bound holds for this instance.
- For some integer $p>=2$, multiplication by $(p-1)!$ is injective on $G$ and $|F|+u<=p(p+1)+1$.

In any rank, if $F$ is weak Sidon and $d(K)>=b_K (F)$ for all $K$, then $S without F$ is nonempty, regardless of $|F|$.]

#proof If @main holds, there are at least $1+d(H)$ occupied $H$-cosets. Each one outside the $b_H (F)$ completely forbidden cosets contributes at least one allowed sum. Counting all their points before removing $F$ gives the other bound $B_H$. The second count is essential when $u>1$, since $A_G<=1$. In the second case, if the full bound fails, Theorem C supplies at least $p(p+1)+1$ distinct sums.

For the final assertion suppose $S subset.eq F$. Then $S$ is weak Sidon, and so is $T$. A relation in $T$ lifts by choosing representatives in $S$ for three terms and adjusting the fourth by a period. Distinct quotient points remain distinct. Theorem B thus forces the full bound. Now $A_H>=1$ contradicts $S subset.eq F$. #qed

== Packing prescribed sums

For a single prescribed target the following threshold suffices. If @main holds and $1+d(K)>=[G:K]$ for every proper $K<G$, then $S=G$. Indeed, a proper stabilizer would force $T$ to occupy the entire quotient, and a nonempty sumset with stabilizer $G$ equals $G$.

#th[Theorem 12][Let $r<=3$ and let $k>=0$ be an integer. Suppose that, for every proper subgroup $K<G$,
$ 1+d(K) >= [G:K]+k r. $ <margin>
For any sequence of $k+1$ prescribed targets in $G$, repetitions allowed, the following assertions hold.
- If $|W(e)|>=k+1$ for every $e$, there are realizations using pairwise disjoint sets of element-label pairs.
- For single weights, if deleting any set of at most $k r$ elements leaves a basis of $M$, there are pairwise element-disjoint bases realizing the targets.]

#proof Write $m'(K)$ for the rank sum after deleting $b$ element-label pairs. Each deletion removes at most one element from one fibre in any given quotient. Thus, for each proper $K$,
$ 1+m'(K)-r >= 1+d(K)-b >= [G:K]+k r-b. $
If $b<=k r$ and at least one basis sum remains attainable, Theorem A and the preceding threshold give full coverage, even if some lists have become empty.

Select a realization of the first target, remove its $r$ pairs and continue. Before each choice, either every list still has a label or the deletion hypothesis supplies a basis. In the single-weight case each used element becomes unavailable. #qed

*Example.* In rank three, take $k=1$. If deleting any set of at most three elements leaves a basis and $m(K)>=[G:K]+5$ for all proper subgroups, then any two prescribed single-weight sums occur on disjoint bases. Taking both targets equal to zero gives two disjoint zero-sum bases.

#pagebreak()

= Formal verification

The proof uses Lean 4.37.1 and Mathlib’s abstract matroid interface. The rank-three argument assumes no representation of the matroid. The characteristic-zero proof supplies the rank-two and addition-theorem inputs. Theorem B uses the finite case of Theorem A, and the finite model extends the numerical bounds of Theorems A and C. The table gives selected declarations in the #raw("SS3") namespace.

#block(width:100%)[
#set text(size:9.8pt)
#table(columns:(1fr,auto), inset: (x:6pt,y:4.3pt),stroke:none,
table.hline(stroke:.55pt+accent),
table.header([*Statement*],[*Lean declaration*]),
table.hline(stroke:.35pt+accent),
[Theorem A, finite group and possibly empty lists], [#raw("list_weight_bound")],
[Theorem A, arbitrary group and nonempty lists], [#raw("rank_three_abelian")],
[Theorem B, two cosets], [#raw("obstruction_of_failure")],
[Theorem B, strict size inequality], [#raw("TwoCosets.strict_size")],
[Theorem C, torsion in the quotient], [#raw("torsion_gap_quotient")],
[Corollary 7, weak Sidon image], [#raw("bound_of_weakSidon")],
[Corollary 8, single weights], [#raw("singleton_bound_torsion_corank")],
[Corollary 9, symmetric bound], [#raw("symmetric_singleton_bound")],
[Corollary 10, indexed direct sums], [#raw("StableFamily.sigma")],
[Theorem 11, full bound], [#raw("many_outside")],
[Theorem 11, small forbidden sets], [#raw("many_outside_small")],
[Theorem 11, weak Sidon sets], [#raw("outside_weakSidon")],
[Theorem 12, resilience], [#raw("sums_eq_univ_of_removal_rank_le_three")],
[Theorem 12, disjoint pairs], [#raw("pack_target_sums_rank_le_three")],
[Theorem 12, disjoint bases], [#raw("pack_target_bases_rank_le_three")],
table.hline(stroke:.55pt+accent))
]
The predicate #raw("Bound") moves the rank term to the right before comparing natural numbers. For Corollary 10 the representation hypothesis records the ranks of all subsets and identifies indexed bases with nonsingular column families. Theorem 12 uses a list of targets, so repeated values retain their multiplicities. 

The source archive includes the proof modules, a transitive axiom audit and a kernel replay program. The audit checks the dependencies of every project declaration against the three standard axioms #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound"). Replay begins with external libraries and checks the project declarations in dependency order. The recorded run covered all 1,114 declarations in 128 project modules.

#refs[
[1] A. Schrijver and P. D. Seymour. #link("https://ir.cwi.nl/pub/1609/1609D.pdf")[Spanning trees of different weights]. _DIMACS Series in Discrete Mathematics and Theoretical Computer Science_ *1* (1990), 281–288.

[2] M. DeVos, L. Goddyn and B. Mohar. #link("https://doi.org/10.1016/j.aim.2008.11.003")[A generalization of Kneser’s addition theorem]. _Advances in Mathematics_ *220* (2009), 1531–1548.

[3] C. Ding. #link("https://doi.org/10.5281/zenodo.25656108")[The Schrijver–Seymour inequality for representable matroids]. Preprint, 2026.
]

#v(4pt)
#text(9.2pt, fill:accent)[*Disclosure.* AI assistants contributed to the proof, formalization, review and writing. This research manuscript has not undergone external peer review.]
