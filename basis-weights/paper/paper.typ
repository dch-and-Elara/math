#import "style.typ": *
#show: paper.with("10.5281/zenodo.25866615", "Basis weights of representable matroids", "The Schrijver–Seymour inequality for representable matroids", [
We prove the Schrijver–Seymour stabilizer inequality for matroids representable over any field, with finite nonempty weight lists in an arbitrary abelian group. The proof uses a determinant-space bound for finite field extensions, including inseparable ones. It applies even when the characteristic divides the order of the label group. Under any injective labelling of the nonzero vectors of a prime-field vector space of dimension $r$ by an abelian group of the same order as the space, basis sums miss at most $r$ targets. Duality gives a second bound, which can be chosen separately in each summand. For a finite group we recover the entire sumset from small minors in quotients. We also study minimum costs, multiplicities and graded polynomial supports.
])

= Basis sums and periods

Let $M$ be a finite matroid on $E$, with rank function $r_M$ and rank $r$. Assign to each element $e$ a nonempty finite set $W(e)$ in an additive abelian group $G$. Each basis contributes all sums obtained by choosing a weight independently from each of its elements. Write
$ S = union.big_(B " basis of " M) { sum_(e in B) w_e : w_e in W(e) }, quad
H = { h in G : S+h=S }. $
For a coset $Q in G\/H$, put $E_Q = {e in E : W(e) inter Q != emptyset}$. An element may appear in several such sets. The group $H$ is finite, since translation of a fixed member of $S$ embeds $H$ into $S$.

#th[Theorem 1][
Suppose $M$ is representable over a field. Then
$ |S| >= |H| (1-r+sum_(Q in G\/H) r_M (E_Q)). $ <bound>

]

For single weights and trivial stabilizer, the right side of @bound is the sum of the ranks of the weight classes less $r-1$. Schrijver and Seymour [1, Conjecture 4.2] proposed this inequality and established the prime cyclic case [1, Theorem 2.1]. DeVos, Goddyn and Mohar [2] formulated the stabilizer bound and studied multiple weights. Here the field and the group are independent. No condition on torsion is required. The result includes all graphic and regular matroids as well as representations confined to positive characteristic.

The role of the stabilizer can already be seen on a free matroid. Each element lies in its unique basis, and $r_M (E_Q)$ counts how many lists meet $Q$. With $pi:G arrow.r G\/H$ the quotient map, @bound becomes
$ |S| >= |H| (sum_(e in E) |pi(W(e))| - r + 1), $
the usual iterated sumset bound. The rank in @bound measures what remains of this count when different elements can substitute for one another in a basis.

Section 2 proves a dimension bound for determinants over field extensions. Section 3 uses a graded rational function field to encode finite groups. Section 4 passes to arbitrary abelian groups and lists, then applies the result to finite geometries and linear codes. Sections 5–6 treat duality and minors. Sections 7–10 concern optimization, graphs and polynomial supports.

#pagebreak()
= A dimension bound for determinants

For a finite-degree extension of fields $L\/K$ write $q=[L:K]$. We allow inseparability. For a $K$-subspace $U$ of an $L$-space, put $B(U)={a in L:a U subset.eq U}$. This is an intermediate field when $U$ is finite-dimensional. Indeed, a nonzero scalar preserving $U$ acts injectively on it and hence surjectively. Its degree divides both $q$ and $dim_K U$.

#th[Theorem 2. Determinant spaces][
Let $r>=1$, let $V subset.eq L^r$ be a $K$-subspace, and let $D$ be the $K$-span of $det(v_1,...,v_r)$ with $v_i in V$. Write $D(V)=D$ and put $F=B(D)$. Then
$ dim_K D >= dim_K ⟨F V⟩_K -(r-1)[F:K]. $ <stabdet>
]

The diagonal case $V=V_1 times dots times V_r$ gives the linear Kneser inequality for the span of products $V_1 dots V_r$ when the factors are nonzero. For two factors see Bachoc, Serra and Zémor #refno(8). The general case allows dependencies among the coordinates of the same column. We use a critical product argument in the ambient vector space. Dimensions in the next three subsections are over $K$.

#proof We first establish two auxiliary facts.

== Critical products

Let $W$ be a $K$-subspace of an $L$-space, with $q$ dividing $N=dim W$. Put $B=B(W)$ and $b=[B:K]$. We claim that for $K$-spaces $H subset.eq W$ and $J subset.eq L$,
$ J H subset.eq W, quad dim H + dim J >= N+b quad ==> quad J subset.eq B. $ <critical>
Products of spaces denote spans of products. If $H=W$ the claim follows immediately. Otherwise choose a pair $(X,A)$ with $X$ proper in $W$, $A X subset.eq W$, $dim X+dim A>=N+b$ and $dim X$ maximal. Such a pair exists if the remaining case occurs.

Let $P=K(A)$ and $f=[P:K]$. Then $f>=dim A>b$ and $f ∣ N$. If $A X subset.eq X$, then $P subset.eq B(X)$, so $f ∣ dim X$, impossible since $N-f<dim X<N$. Thus take $x in X$ with $A x$ not contained in $X$. Set
$ Y=X+A x, quad C={a in A:a x in X}. $
Rank–nullity modulo $X$ gives $dim Y+dim C=dim X+dim A$. Also $C Y subset.eq W$ since $C A x=A C x subset.eq A X$. Thus $Y=W$ by maximality. Now $Z=X+P x$ contains $W$ and is stable under $A$, since $A X subset.eq W$ and $A P x subset.eq P x$. Hence $f ∣ dim Z$. But $N<=dim Z<=dim X+f<N+f$, so $Z=W$. This forces $P subset.eq B$, contradicting $f>b$ and proving @critical.

We need the following consequence. Suppose functions $g,f:W arrow.r L$ satisfy
$ g(v) w - f(w) v in W quad (v,w in W). $ <cross>
Then both functions take values in $B$. To see this, let $R_f$ consist of pairs $(v,a) in W times L$ with $a w-f(w)v in W$ for all $w in W$. This is a $K$-space, even for arbitrary functions $f,g$. Its projection onto $W$ is surjective and has kernel $0 times B$. Write $J_f$ for the image under projection to $L$ and $H_f={v:(v,0) in R_f}$. Thus
$ dim J_f+dim H_f=N+b. $
Interchanging the variables gives the same identity with $g$. We have $J_f H_g subset.eq W$, because $x in H_g$ implies $g(v)x in W$, hence $f(x)v in W$ by @cross and then $a x in W$ for $(v,a) in R_f$. If $dim H_g>=dim H_f$, apply @critical to $H_g,J_f$. This puts $g(W)$ in $B$, and @cross gives $f(W) subset.eq B$ as well. The other case follows by symmetry.

== A maximal frame

Assume for now that $K$ is infinite. We use a rank observation. For two linear maps $A,C$ between finite-dimensional $K$-spaces, the rank of $A+t C$ is at least that of $A$ outside a finite set of $t$, by a nonvanishing minor. If it is also at most that of $A$ outside a finite set, then $C(ker A) subset.eq "im" A$. Indeed, if $A z=0$ and $C z$ lies outside the image, append $C z$ to images $A y_i$ forming a basis. The resulting family remains independent for almost all $t$ after replacing $A y_i$ by $(A+t C)y_i$. For $t!=0$ its last vector is $(A+t C)(z/t)$, a contradiction.

We first prove a hyperplane estimate in a form that only needs a test space $D_0 subset.eq L$ containing all determinants from $V$. Suppose $q>1$ and
$ c det(V,...,V) subset.eq D_0 quad ==> quad c in K. $ <test>
We show $dim V<=q+r-2$. This is immediate if $dim V<q$. Otherwise choose the largest integer $j>=0$ for which some frame $x=(x_1,...,x_j) in V^j$ satisfies
$ W=V+sum_(i=1)^j L x_i, quad dim W >= (j+1) q. $ <layer>
Here $j<r$ by the ambient dimension. Maximize $dim W$ among frames of this length. Denote by $A_x:L^j arrow.r L^r slash V$ the map $a arrow.r.bar sum_i a_i x_i$ modulo $V$, so $dim W=dim V+"rank" A_x$.

In fact $dim W=(j+1)q$. Choose $v in V$ maximizing the rank of $a arrow.r.bar a v$ modulo $W$, for $a in L$. Put $W'=W+L v$. The kernel of this map lies in $B(W')$. Indeed, varying $v$ along $w in V$ in the rank observation gives $a w in W'$ for every kernel element $a$, and the $L$-span of the frame and $v$ is already stable. Thus, with $b'=[B(W'):K]$,
$ dim W+q-dim W' <= b'. $
By maximality of $j$, $dim W'<(j+2)q$. Both dimensions in this strict inequality are divisible by $b'$, so $dim W'<=(j+2)q-b'$. Combining the inequalities proves the equality.

== Simultaneous lifting

Among the maximizing frames choose one also maximizing the rank of the following $K$-linear map, depending affinely on $x$,
$ (c,f) arrow.r.bar (w arrow.r.bar c w - sum_i f_i(w)x_i mod V), $ <lift>
where $c in L$ and $f:V arrow.r L^j$ is $K$-linear. Write $B=B(W)$. For each $c in B$ there is a lift $f$ making @lift zero. Choose coefficients on a basis of $V$ and extend linearly.

Vary the $i$th column by $t v$, $v in V$. The rank of $A_x$ stays maximal outside a finite set, so the rank of @lift cannot increase there. Its direction on $(c,f)$ is $w arrow.r.bar -f_i(w)v$ modulo $V$. By the rank observation this direction lies in the image of @lift. Thus for each $v$ some $d(v) in L$ satisfies
$ f_i(w)v-d(v)w in W quad (w in V). $
For each $z in W$ choose $u(z) in V$ with $z-u(z) in sum_i L x_i$, taking $u(z)=z$ on $V$. The functions $f_i compose u$ and $d compose u$ satisfy the same relation on $W$, since the error terms lie in $sum_i L x_i$. Since $q ∣ dim W$, @cross shows that $f_i(w) in B$ for all $w$. This holds for every slot of the same lift, proving
$ B V subset.eq V+sum_i B x_i. $ <improve>

We claim that $B det(V,...,V) subset.eq D_0$. Induct on the number of slots whose entries are outside the finite set of frame vectors. If all entries are in that set, the determinant vanishes since $j<r$. Otherwise move a scalar of $B$ into one outside slot. By @improve the term with a vector of $V$ is in $D_0$. Each other term has a coefficient in $B$ and one fewer outside slot, so induction applies. This proves the claim and @test yields $B=K$.

In particular $W$ is proper since $q>1$, whence $j<=r-2$. Varying each slot of $A_x$ in the same way shows that if $a in ker A_x$, then $a_i V subset.eq W$, so $a_i in B=K$. Thus $dim ker A_x<=j$ and $dim V<=dim W-j q+j=q+j<=q+r-2$.

== From a hyperplane to the stabilizer field

Suppose first that $B(D)=K$ and $K$ is infinite. If $q=1$ the bound $dim V<=dim D+r-1$ follows from $dim V<=r$ and the fact that equality forces $D=L$. For $q>1$ take a nonzero $K$-linear functional $lambda:L arrow.r K$. The pairing $(a,b) arrow.r.bar lambda(a b)$ is nondegenerate since multiplication by a nonzero element is bijective. Put $T=D^perp$. Every determinant on $T times V subset.eq L^(r+1)$ lies in $ker lambda$, by expansion along the first coordinate. If a scalar $c$ takes all these determinants into $ker lambda$, testing a vector in $T times 0$ and $r$ vectors in $0 times V$ gives $c D subset.eq T^perp=D$. Thus @test holds. The hyperplane estimate gives
$ dim V + q - dim D <= q + r - 1. $

For finite $K$, pass to $L(t) slash K(t)$. A $K$-basis of $L$ remains a basis there. Independence follows by clearing denominators and comparing coefficients, and the span is a finite-dimensional domain containing $L$ and $K(t)$, hence a field. The same coefficient argument preserves dimensions of the extended spaces $V,D$. Multilinearity gives exactly the extension of $D$ as determinant span. If a rational function stabilizes that span, multiply it by a common nonzero denominator in $K[t]$ for its coordinates and the coordinates of its products with a basis of $D$. Every coefficient of the resulting polynomial in $L[t]$ stabilizes $D$, so belongs to $K$. The extended stabilizer is therefore $K(t)$. Applying the infinite-field case proves the same bound.

Finally take $F=B(D)$ as base field and replace $V$ by its $F$-span. Multilinearity and $F D=D$ leave the determinant space unchanged. Multiplying the resulting bound by $[F:K]$ gives @stabdet. #qed

= Single weights in a finite group

Suppose $B$ is a finite abelian group and the columns $v_e in k^r$ represent our matroid over an arbitrary field $k$, with $r>0$. Let $w:E arrow.r B$ be single weights and let $T$ be the set of basis sums, with trivial stabilizer. We prove
$ |T| >= 1-r+sum_(g in B) r_M(w^(-1)(g)). $ <finite>

Give a variable $X_g$ to each $g in B$ and grade $k[X_g:g in B]$ by $deg X_g=g$. Let $L$ be its fraction field and $K$ the subfield of quotients of homogeneous polynomials of degree zero. Put $u_g=X_g$. Then $u_g u_h$ is a nonzero $K$-multiple of $u_(g+h)$, since multiplying numerator and denominator of their ratio by $X_(-(g+h))$ makes both degrees zero. The $u_g$ are independent over $K$ by clearing denominators and separating homogeneous components. Every homogeneous polynomial of degree $g$ is in $K u_g$ by the same ratio argument. Their span therefore contains the polynomial ring and is a finite-dimensional domain over $K$, hence equals $L$. This construction works when the characteristic divides $|B|$.

Let $V$ be the $K$-span of $u_(w(e)) v_e$ in $L^r$. Independence of the symbols separates the columns by label, and extending $k$ to $K$ preserves ranks by minors. Thus
$ dim_K V=sum_g r_M(w^(-1)(g)), quad D(V)=⨁_(s in T) K u_s. $
The second equality follows by expanding determinants on generating columns. The product of the column symbols is a nonzero scalar multiple over $K$ of the symbol of their sum, and the remaining determinant is nonzero exactly for a basis. If $c=sum_g c_g u_g$ stabilizes $D(V)$, multiplication by $u_s$ takes distinct summands to distinct degrees. Every $g$ with $c_g!=0$ must satisfy $g+T subset.eq T$, so $g=0$. Since $K u_0=K$, Theorem 2 proves @finite.

= From arbitrary lists to the finite case

#proof #emph[of Theorem 1.] For $r=0$ the only basis is empty, $S={0}$, and the inequality is an equality. Assume $r>0$ and discard loops. They contribute no rank to any $E_Q$.

*Quotient and translate.* Let $pi:G arrow.r G\/H$ be the quotient map. Denote the set of projected labels on nonloops by $Lambda$ and let $Gamma=⟨Lambda-Lambda⟩$. Put $S_0=pi(S)$. It has trivial stabilizer because $S$ is a union of whole $H$‑cosets and $H$ is its full stabilizer. Choose $lambda_0 in Lambda$. Subtract $lambda_0$ from every projected label. All new labels belong to $Gamma$ and the resulting basis sums form $T=S_0-r lambda_0$, still aperiodic. In particular $|S|=|H| |T|$.

*Replace lists by parallel columns.* For each element make one copy of its representing column for every distinct translated label in its list. Denote the resulting matroid by $N$ and the single label map by $w$. A basis uses at most one copy of any element and projects to an original basis. Conversely, every admissible choice on an original basis lifts. The set of sums is therefore exactly $T$, and the fibre of $g$ has rank $r_M (E_(g+lambda_0))$.

*Keep periods under control.* Write the finitely generated group $Gamma$ as $A_0 ⊕ ZZ^b$, with $A_0$ finite. Choose a positive integer $L$ larger than every absolute difference of free coordinates between members of
$ J=w(E(N)) union T union (T+(T-T)). $
Reduction on the free coordinates gives a homomorphism
$ rho: Gamma arrow.r B=A_0 ⊕ (ZZ\/L ZZ)^b $
injective on $J$.

To see why the third set in $J$ is needed, let $h$ stabilize $rho(T)$. Fix $t_0 in T$ and write $h=rho(t)-rho(t_0)$ for some $t in T$. For every $s in T$ the image of $s+t-t_0$ lies in $rho(T)$. Injectivity on $J$ implies $s+t-t_0 in T$. Thus $t-t_0$ stabilizes $T$, forcing $t=t_0$ and $h=0$. Injectivity on labels preserves the fibre ranks. Applying @finite to $rho compose w$ and multiplying by $|H|$ proves @bound. #qed

== Arbitrary relabellings over a prime field

#th[Corollary 2.1][
Let $p$ be prime, let $r>=1$ and let $G$ be #emph[any] abelian group of order $p^r$. Assign distinct elements of $G$ to the nonzero vectors of $FF_p^r$ in any order. The sums on vector-space bases miss at most $r$ elements of $G$. If any element is missed, the stabilizer is trivial.
]

#proof Give the unused label to the zero vector, a loop. Let $|H|=p^h$ and $m=[G:H]=p^(r-h)$. Each coset has $p^h$ vectors, so its rank is at least $h$. A coset missing the loop has rank at least $h+1$, because a subspace of dimension $h$ has exactly $p^h$ elements and includes zero. Hence @bound gives
$ |S| >= p^h (m(h+1)-r). $
If $h=0$ this gives $|G|-r$. Otherwise $m>=1+(r-h)$, so $m h>=r$ and $S=G$. #qed

For $p=2$ the columns are the points of $op("PG")(r-1,2)$. For odd $p$ we keep all nonzero scalar multiples, each with its own label. The result allows both cyclic and elementary abelian label groups, with no compatibility between the bijection and addition.

== Information sets of linear codes

Let $A$ generate a linear code of dimension $r$ over a finite field. Its information sets are precisely the $r$-subsets of columns on which the restriction map of the code is bijective. They index the nonsingular maximal minors of a full-row-rank generator matrix. Thus for list-labelled coordinates the number of attainable sums on information sets is at least
$ |H| (1-r+sum_(Q in G\/H) dim pi_(E_Q)(cal(C))), $
where $pi_J$ denotes puncturing the code $cal(C)$ to coordinates in $J$. Indeed, the dimension of that image is the column rank on $J$. In particular the formula applies to a binary code with labels in a binary vector space. Section 5 gives a second bound using the complementary coordinate sets.

= The two sides of a colour count

Let $K<=G$. Call the elements of $G\/K$ colours. For a colour $C$, let $u_C$ and $l_C$ be the largest and smallest number of times that $C$ occurs in a labelled basis. In addition to $E_C$, write $E_(overline(C))={e: W(e) without C != emptyset}$. These two sets may overlap. An independent set of maximum size in either one extends to a basis, so
$ u_C=r_M (E_C), quad l_C=r-r_M (E_(overline(C))). $ <extrema>
Define
$ U(K)=sum_C u_C-r, quad V(K)=r-sum_C l_C, quad D(K)=max{U(K),V(K)}. $ <profile>
Both excesses are nonnegative. The sum $U(K)+V(K)$ is the sum of the ranges $u_C-l_C$. Theorem 1 gives the contribution from $U(H)$.

#th[Theorem 3. Two-sided list bound][
If $M$ is representable over a field, then
$ |S| >= |H|(1+D(H)). $ <two>

]

#proof Project the lists to $Q=G\/H$, discarding repetitions within each list. Make a parallel copy for every pair $(e,C)$ with $C$ available at $e$. The resulting matroid $N$ has rank $r$, and a single label $C$ on each copy. It is represented by repeating columns. Its sumset $T$ is the image of $S$ and has trivial stabilizer. Let $F_C$ be its colour classes. We have
$ r_N (F_C)=u_C, quad r_(N^*) (F_C)=|F_C|-r+r_N (E(N) without F_C)=|F_C|-l_C. $
A representation of the dual over the same field is obtained by using a basis of the kernel of the representing matrix as rows. Equivalently, restrict the coordinate functionals to that kernel. The joint rank of the functionals in a set $A$ is the dimension of the kernel less the dimension of vectors in it supported outside $A$, giving the dual rank formula.

The dual sumset is the total weight of all copies minus $T$. Its size and stabilizer are unchanged. Theorem 1 on $N$ and $N^*$ gives $|T|>=1+U(H)$ and $|T|>=1+V(H)$, respectively. Since $S$ is a union of $H$-cosets, this proves @two. #qed

This proof takes the dual #emph[after] expanding the lists. A coloop with two distinct labels already shows the difficulty with reversing that order. In the original dual, its two choices disappear.

#tag[An unbounded improvement.] On a cycle of length $n>=4$ label the edges $0,1,...,n-1$ in $ZZ$, allowing the edge labelled $0$ also to take $1$. Write $a=n(n-1)/2$. The sums are exactly $a-i$ for $0<=i<n$. Indeed, when edge $i>0$ is omitted, switching the first label adds one and gives the old sum for omission of $i-1$. Each colour is avoidable. The colour $1$ has rank two and all others have rank one. Thus $H={0}$, $U=2$ and $V=n-1$. Theorem 1 gives three values, and @two gives the exact number $n$.

= Blocks and small colour ranges

== A separate choice in each summand

Let $M=⨁_i M_i$ be a finite direct sum, with the lists restricted to each summand. Compute $D_i (K)$ as in @profile within $M_i$. Let $T_i$ be its set of attainable sums projected to the #emph[common] quotient $Q=G\/H$.

#th[Theorem 4. Block bound][
Suppose each block is representable over a field, which may depend on the block. Then
$ |S| >= |H|(1+sum_i D_i (H)). $ <blocks>

]

#proof Each $T_i$ is aperiodic, since a period of a summand is a period of the sum $T=sum_i T_i$. Apply Theorem 3 in $Q$ to each one. The aperiodic sumset inequality of Kneser gives $|T|>=1+sum_i (|T_i|-1)$, proving @blocks. The sumset inequality also follows by applying Theorem 1 to a free matroid with lists $T_i$. #qed

For example, take a three-element circuit with three distinct labels and its dual with three distinct labels, using disjoint coordinate factors of the label group. In the circuit the two excesses are $1,2$ and in its dual they are $2,1$. If the labels in each factor are $0,1,2$ in $ZZ$, each summand has three consecutive sums, and the total set of nine sums is aperiodic. The separate choices in @blocks give five, whereas a single global choice gives four.

== Removing forced occurrences

Let $N$ again be the matroid of copies in $Q$, and abbreviate $U=U(H)$, $V=V(H)$. The following reduction works without a representation.

#th[Proposition 5. A minor of rank $V$ and corank $U$][
There is a deletion followed by a contraction of $N$ with rank $V$ and corank $U$. Every colour class is independent in both the minor and its dual. Its colour-count vectors are precisely $x-l$, where $x$ runs over the original vectors and $l=(l_C)_C$. In particular the new sumset is a translate of $T$.
]

#proof In each colour class keep a basis of its restriction and delete the other elements. This preserves all feasible count vectors. Indeed, for a deleted $e$ in a basis $B$, the retained elements of its colour span $e$, so at least one of them is outside the closure of $B without {e}$. Replace $e$ by that element and repeat. The class sizes are now $u_C$.

Dualize, so the count vectors become $u-x$. Repeat the deletion in each class, now keeping $u_C-l_C$ elements. Dualizing back gives the vectors $(u-l)-(u-x)=x-l$. This second operation in the original orientation is a contraction. The final size is $U+V$ and the rank is $r-sum_C l_C=V$. Each class of size $u_C-l_C$ can be filled or avoided, giving both independence statements. #qed

#th[Corollary 6. Arbitrary matroids][
For any finite matroid, @two holds if $min{U,V}<=3$. For every integer $p>=2$ such that multiplication by $(p-1)!$ is injective on $Q$ one has
$ |T| >= 1+min{D(H),p(p+1)}. $ <gap>
]

#proof In Proposition 5 the side of smaller rank has rank at most three under the first hypothesis. All its colour classes are independent. The rank-three theorem #refno(3) therefore gives one plus its corank, which is the larger of $U,V$. For @gap, apply the arbitrary-rank theorem of #refno(3) to $N$ and $N^*$ and take the larger result. #qed

The choice $p=2$ is unconditional. Thus a failure of @two requires $min{U,V}>=4$ and $max{U,V}>=7$, so the minor in Proposition 5 must have at least eleven elements. A block satisfying the small-parameter condition of Corollary 6 can be used in Theorem 4 without any field assumption.

== Recovering every attainable sum

Suppose $G$ is finite. For a proper subgroup $K$ put $m_K=[G:K]$ and let $pi_K:G arrow.r G\/K$ be the quotient map. Retain exactly the subgroups for which $D(K)<=m_K-2$. This test uses only the ranks in @extrema.

#th[Corollary 6.1. Small minors in quotients][
Let $M$ be representable over any field. For each retained $K$, form the matroid of copies for $pi_K(W)$ and apply Proposition 5. The resulting minor $N_K$ has at most $2(m_K-2)$ elements. Write $S_K$ for its basis sums and $t_K=-sum_C l_C C$ in $G\/K$. For every $g in G$,
$ g in S quad <==> quad t_K+pi_K(g) in S_K " for every retained " K. $
]

#proof Proposition 5 uses no aperiodicity. In each quotient it gives $S_K=t_K+pi_K(S)$ and size $U(K)+V(K)<=2(m_K-2)$ for the ground set. This proves the forward implication. Conversely, if $g in.not S$, the whole coset $g+H$ is missing. Thus $H$ is proper and @two gives
$ 1+D(H)<=|pi_H(S)|<=m_H-1. $
The subgroup $H$ is retained and its test fails. #qed

In particular the procedure needs no advance knowledge of $H$. If no subgroup is retained, every target occurs. With an addition table for $G$, explicit lists and a rank oracle for $M$, one can compute all of $S$ in $O(4^n)$ operations up to a polynomial factor in the input size, where $n=|G|$. Enumerate subgroups by testing subsets. Ranks of copies are ranks of their projections, and the dual rank formula permits both deletions by greedy selection. For the trivial subgroup, at most $4^n$ subsets of its minor need testing. Every nontrivial subgroup has index at most $n/2$, so at most $2^n$ subsets suffice for each of at most $2^n$ such subgroups. Test each subset for being a basis and intersect the translated preimages of the resulting sumsets.

= Prescribed sums at minimum cost

Give each element a cost $c(e)$ in a linearly ordered abelian group. Let $S_"opt"$ be the label sums obtained by the bases of globally minimum cost. For each distinct cost $t$ let $F_t$ and $F_(<t)$ be the sets of elements of cost at most $t$ and strictly below $t$. Put
$ M_t=(M|F_t) slash F_(<t), quad D_c (K)=sum_t D_(M_t) (K). $
The lists are inherited from the original elements. The ranks can be computed on the original matroid, since
$ r_(M_t) (A)=r_M (F_(<t) union (A inter F_t))-r_M (F_(<t)). $

#th[Theorem 7. The optimal face][
Write $H_o="stab"(S_"opt")$. If $M$ is representable over a field, then
$ |S_"opt"| >= |H_o| (1+D_c (H_o)). $ <opt>
The same holds if every layer has rank at most three. For single weights it suffices that each layer has rank or corank at most three. When $G$ is finite, every prescribed sum occurs at minimum cost if
$ 1+D_c (K)>=[G:K] quad "for every proper subgroup" K<G. $ <optall>
]

#proof List the costs as $t_1<dots<t_m$. On a nonempty ground set the cost of a basis $B$ is
$ r t_m - sum_(j=1)^(m-1) (t_(j+1)-t_j) |B inter F_(t_j)|. $
Extending a basis one prefix at a time maximizes every prefix count simultaneously. All gaps are positive, hence optimality is equivalent to taking a basis in each prefix. By the contraction rule this means choosing bases independently in the layers $M_t$. The empty ground set has just the empty basis. Thus $S_"opt"$ is the sum of the layer sumsets. Apply Theorem 4, using closure of representability under restriction and contraction, or apply Corollary 6 in each layer. If $H_o$ is proper, @optall and @opt force every $H_o$-coset to occur. If $H_o=G$ the claim follows from nonemptiness. #qed

== Several allowed values

For a forbidden set $F subset.eq G$ let $b_K (F)$ count the $K$-cosets contained in $F$. The unrestricted minimum cost may be attained at many distinct sums outside $F$.

#th[Corollary 8][
In the setting of Theorem 7 with $G$ finite, at least $u$ distinct sums outside $F$ occur at minimum cost if $u$ is a nonnegative integer and, for every $K<=G$,
$ max{1+D_c (K)-b_K (F), |K|(1+D_c (K))-|F|}>=u. $
]

#proof Use $K=H_o$. At least $1+D_c (K)$ cosets occur. Each that is not wholly forbidden contributes at least one allowed point. Alternatively count all points in those cosets and subtract $|F|$. #qed

The optimal-face criterion asks when the unconstrained minimum already realizes the requested labels. For single labels and a finite forbidden set, the proximity theorem of Liu, Oki and Xu #refno(4) concerns the number of exchanges needed to reach a minimum-cost avoiding basis when a change of basis is required.

== Minimum spanning trees

 For a connected graph the layers are obtained by contracting the cheaper edges and retaining the edges of the current cost. A basis in the graphic matroid is a connected set of $|V|-1$ edges. Thus @optall gives a sufficient condition for every target to occur on a minimum spanning tree. Rank queries use only the number of components of a subgraph, as in Corollary 10. The test needs no prior knowledge of the stabilizer of the optimal sums.

On a square with edge costs one and a diagonal of cost two, label the sides $0,1,2,3$ in $ZZ\/4$. The first layer is the four-cycle. The diagonal becomes a loop upon contraction of all four sides, so its label does not affect the answer. There are four optimal trees.
#align(center)[
#set text(size:10pt)
#table(columns:(155pt,43pt,43pt,43pt,43pt),align:(left,center,center,center,center),stroke:none,inset:5pt,fill:(_,j)=> if j==0 {rgb("#e4eef0")} else if j==2 {rgb("#f1f5f6")},
  [*Label of the omitted side*], [$0$], [$1$], [$2$], [$3$],
  [Cost of the tree], [$3$], [$3$], [$3$], [$3$],
  [Sum modulo four], [$2$], [$1$], [$0$], [$3$])
]
The second layer contributes zero, so $D_c (K)$ equals three for the trivial subgroup and one for the subgroup of order two. Both tests in @optall hold with equality.

= How many bases realize a prescribed sum?

Assume that $G$ is finite and nontrivial. Write $m=|E|$ and let $N_s$ count distinct bases that admit a choice of labels summing to $s$. Different choices on the same basis count just once. Call a system $b$-robust if every target can still be reached by a basis of $M$ disjoint from any prescribed set of at most $b$ elements.

#th[Theorem 9. Multiplicity and packing][
Suppose $M$ is representable over a field, $r>=|G|-1$, and $b>=0$ is an integer. For each maximal proper subgroup of $G$ and each of its cosets $C$, suppose that $E_(overline(C))$ still has rank $r$ after deletion of any $b$ or fewer elements. Then the system is $b$-robust. In particular, for every $s in G$,
$ N_s >= max{ b+1, ceil(binom(m,b) / binom(m-r,b)) }. $ <multi>
In particular $m^b<=N_s (m-r)^b$. Every ordered list of $1+floor(b/r)$ targets, with repetitions allowed, has realizations on pairwise disjoint bases.
]

#proof After deleting $Z$, $|Z|<=b$, the remaining matroid has rank $r$. Each coset of a proper subgroup lies in a coset of a maximal proper subgroup, hence can be avoided completely by some surviving labelled basis. For every proper $K$ all lower counts in @extrema vanish. Thus $V(K)=r$. If the remaining sums had proper stabilizer $K$, Theorem 3 would give at least $1+r>=|G|>=[G:K]$ occupied cosets, forcing full coverage. This proves robustness.

Since $r>0$, selecting one element per realizing basis gives a hitting set of size at most $N_s$. Robustness forces its size to exceed $b$. Also $b<=m-r$, since at least $r$ elements must survive. Count pairs $(Z,B)$ where $|Z|=b$ and $B$ realizes $s$ and avoids $Z$. Each $Z$ occurs at least once. Each such $B$ occurs exactly $binom(m-r,b)$ times. This proves @multi. For $b>0$, each factor $(m-j) slash (m-r-j)$ in the ratio, $0<=j<b$, is at least $m slash (m-r)$. For $b=0$ the ratio is one. Finally choose the bases in order, deleting each one's elements before the next choice. At most $b$ elements have been deleted before the last step. #qed

#tag[An alternative for single labels.] Suppose every deletion of at most $b$ elements preserves rank. For single weights, the same conclusions hold at positive rank if, for each proper $K$ of index $q$,
$ 1+max{U(K)-b, V(K)-(q-1)b}>=q. $
Indeed, deleting one element can decrease the upper count only in its own colour and by at most one. The lower count can increase only in the other $q-1$ colours, by at most one in each. Apply Theorem 3 to the surviving matroid and use the same counting argument.

== A test on cuts

#th[Corollary 10][
Let a connected graph have $n>=|G|$ vertices and $m$ edges. For every nontrivial cut and every coset $C$ of a maximal proper subgroup, suppose at least $b+1$ crossing edges each admit a label outside $C$. Then @multi holds for spanning trees with $r=n-1$, and any $1+floor(b/(n-1))$ prescribed targets have edge-disjoint spanning trees.
]

#proof For any fixed $C$, the edges admitting a label outside $C$ meet every cut even after $b$ deletions. They therefore span the graphic matroid. For completeness, orient the edges and represent them by the differences of the endpoint unit vectors over $QQ$. The left kernel on a selected edge set consists of the functions constant on its connected components. Hence its rank is $n$ minus the number of components, including isolated vertices. Theorem 9 applies. #qed

For $b=0$ and single weights the test says precisely that the differences of the labels on each cut generate $G$. Indeed, containment in a proper coset is equivalent to containment of the differences in a proper subgroup. This is a sufficient test for all targets, including zero.

= Group gradings of rank profiles

Take $NN={0,1,...}$. Let $I$ be a finite index set, $V_i$ a family of subspaces in a finite-dimensional vector space over an arbitrary field, and $w_i in G$. Put $f(J)=dim sum_(i in J)V_i$ and $d=f(I)$. Consider
$ cal(B)(f) = {a in NN^I: a(I)=d, a(J)<=f(J) " for every " J subset.eq I}, quad a(J)=sum_(i in J) a_i. $
Let $S_f={sum_i a_i w_i : a in cal(B)(f)}$. For $K<=G$ and $C in G\/K$ write $J_C={i:w_i in C}$ and set
$ D_f (K)=max{sum_C f(J_C)-d, d-sum_C (d-f(I without J_C))}. $ <dim>
Only colours that occur among the labels need be included.

#th[Theorem 11. Linear rank profiles][
With $H="stab"(S_f)$,
$ |S_f| >= |H|(1+D_f (H)). $ <geom>
If $G$ is finite and a value is missing, then $D_f (K)<=[G:K]-2$ for some proper $K$. If $G$ is finite, $d>=|G|-1$ and $f(I without J_C)=d$ for every coset of every maximal proper subgroup, then $S_f=G$.
]

#proof Choose a basis of each $V_i$ and concatenate these column families, retaining their indices. Every column basis gives an element of $cal(B)(f)$. Conversely, for a given $a in cal(B)(f)$, request $a_i$ distinct representatives from the columns of $V_i$. Any subfamily of requests involving groups $J$ has at most $a(J)$ members. The union of its candidate sets has rank $f(J)$. Rado's independent representative theorem #refno(5) gives a column basis realizing $a$. The extremes on a group $J_C$ are $f(J_C)$ and $d-f(I without J_C)$ by @extrema. This proves @geom by Theorem 3. For a missing value take $K=H$, since at least one coset is absent. For the last assertion enlarge each proper coset to a maximal one and argue as in Theorem 9 with $b=0$. #qed

== Positive semidefinite pencils

Write $[g]$ for the formal symbol of $g$ in the group algebra. For $G=ZZ^m$ these are Laurent monomials. For finite $G$ the symbols are indexed directly by group elements.

#th[Theorem 12. Determinant support][
Let $A_i$ be real symmetric or complex Hermitian positive semidefinite matrices of order $d$ with positive definite sum. Put
$ P=det(sum_i [w_i] A_i), quad f(J)="rank"(sum_(i in J) A_i). $
Then $"supp"(P)=S_f$ and @geom holds for this support.
]

#proof Factor $A_i=X_i X_i^*$ and concatenate the $X_i$ into $X$. Give each column of $X_i$ weight $w_i$. Cauchy–Binet over the group algebra gives
$ P=sum_(B: |B|=d) |det X_B|^2 [sum_(e in B) w(e)]. $ <gram>
Here the matrix in the determinant is $X "diag"([w(e)]) X^*$. The coefficient in @gram is a sum of nonnegative real numbers, so identifying equal group values loses no support. For each $J$ the columns in the corresponding blocks have rank $f(J)$ because a matrix and its product with its adjoint have the same rank. The count vectors of nonzero minors are exactly $cal(B)(f)$ by the proof of Theorem 11. #qed

Equal exponent classes can cancel for other matrix products. For example $(1,1) "diag"([g],[g])(1,-1)^"T"=0$. Positive semidefiniteness gives a concrete condition excluding such cancellation.

== Chords and projections

For nonempty sets $A_i$ in a finite-dimensional real space, let $f(J)$ be the affine dimension of their Minkowski sum over $J$. Allow the empty sum to be the origin. For a second construction, let $pi_i:U arrow.r U_i$ be linear maps over a characteristic-zero field, with all spaces finite-dimensional. Take $f(J)$ to be the rank of the joint map $pi_J=(pi_i)_(i in J)$.

#th[Corollary 13][
Both functions satisfy the conclusions of Theorem 11. In the first construction $cal(B)(f)$ consists exactly of the vectors $a$ of total size $d$ for which one can simultaneously choose $a_i$ chords $x-y$, $x,y in A_i$, to form a linearly independent family.
]

#proof The direction space of a Minkowski sum is the sum of the direction spaces. Subtracting two sums proves one inclusion. Fixing all entries but one proves the other. Choose a basis from the actual differences in each direction space and use the independent representative argument of Theorem 11. For projections use the subspaces $"im"(pi_i^*)$ in $U^*$. The sum of the selected subspaces equals the image of $pi_J^*$, which has rank $f(J)$. #qed

#pagebreak()
== Geometric interpretation of the indices

Let $A_i$ be nonempty compact convex sets in $RR^d$ with full-dimensional sum. In $"vol"_d (sum_i x_i A_i)$ for $x_i>=0$, the coefficient at $a$ of total degree $d$ is the mixed volume with multiplicities $a_i$ times the positive multinomial coefficient. By #refno(6), Theorem 6.9, it is positive exactly when $a(J)<=f(J)$ for every $J$, with $f$ the affine dimension of the partial sum. Thus its indices are precisely $cal(B)(f)$, and grouping them gives the same support as grouping the independent chords.

For an irreducible multiprojective variety $X$ over an algebraically closed field of characteristic zero, use the convention in which $a_i$ is the number of hyperplanes imposed in factor $i$. For $a(I)=dim X$, Theorem A of #refno(6) gives exactly the inequalities of $cal(B)(f)$ with $f(J)=dim pi_J (X)$. Irreducibility lets us use the same component for every $J$. Theorem C of #refno(6) supplies a linear representation of this rank function in characteristic zero, so Theorem 11 applies.

= Beyond linear rank profiles

Let $P$ be a nonzero homogeneous polynomial of degree $d$ in the variables $x_i$, with nonnegative real coefficients. Write $F$ for its exponent support. Suppose that whenever $a,b in F$ and $a_i>b_i$, some $j$ with $a_j<b_j$ satisfies $a-e_i+e_j in F$. This is the exchange property of an M-convex support. It holds for nonzero Lorentzian polynomials by Brändén and Huh #refno(7), Theorem 2.25. This use of the support theorem requires no linear representation.

Give $x_i$ the weight $w_i in G$ and let $S$ be the support after substituting $x_i=[w_i]$. Nonnegativity gives $S={sum_i a_i w_i:a in F}$. For $H="stab"(S)$ and each $C in G\/H$, take $u_C$ and $l_C$ to be the extrema of $a(J_C)$ over $F$. Define $U,V,D$ by @profile with $r=d$.

#th[Theorem 14. Graded support][
If multiplication by $(p-1)!$ is injective on $G\/H$, with $p>=2$, then
$ |S|>=|H|(1+min{D(H),p(p+1)}). $
Taking $p=2$ gives the unconditional cutoff six. The full bound $|S|>=|H|(1+D(H))$ holds if $min{U(H),V(H)}<=3$ or if $G$ is torsion-free.
]

#proof Make $d$ copies of each variable and declare a set to be a basis when its count vector belongs to $F$. Every vector occurs since each coordinate is at most $d$. To check basis exchange, remove a copy of $i$ belonging to the first basis but not the second. If the first count at $i$ is no larger than the second, another copy of $i$ can be inserted from the second basis. Otherwise use the exchange property to find $j$ with a larger second count and insert a copy of $j$ from the difference. Thus we have a matroid, and the count extrema are precisely those for its single-weight bases. Apply Corollary 6. For torsion-free $G$, $H$ is trivial and $p$ can be taken arbitrarily large. #qed

#pagebreak()
= Formal verification

The source distribution uses Lean 4.37.1 with Mathlib at the matching release. The project imports the proofs of the rank-three and arbitrary-rank results used from #refno(3). The new arguments start with matroids, representing columns, edge endpoints, subspaces, matrices or polynomials as appropriate. The statement for minimum spanning trees includes the passage from edges to the incidence representation. The determinant statement includes Cauchy–Binet and factorization of the coefficient matrices. The main matrix entry is #raw("Journal.Weights.schrijverSeymour_matrix_all_fields"). The determinant bound and Corollary 2.1 are #raw("Wild.stability") and #raw("Wild.permuted"). The code interpretation uses the same column ranks and nonsingular minors as the matrix statement.

#block(inset:(y:2pt))[
#set text(size:9.4pt)
#show raw: set text(size:8.7pt)
#table(columns:(1.15fr,2.12fr), inset:(x:6pt,y:3.5pt), stroke:none,
  fill: (_, row) => if row == 0 {ink} else if calc.odd(row) {rgb("#eff4f5")},
  table.header(text(white,weight:"semibold")[Result], text(white,weight:"semibold")[Selected Lean declarations in SS3]),
  [Two-sided bound], [#raw("LinearModel.twoSided") · #raw("matrix_twoSided")],

  [Direct sums], [#raw("spread_sigma") · #raw("represented_blocks")],
  [Reduction by minors], [#raw("colourTrimMinor_count_vectors")],
  [Arbitrary matroids], [#raw("twoSided_of_small") · #raw("twoSided_gap")],
  [Quotient tests], [#raw("LinearModel.small_iff") · #raw("small_support")],
  [Minimum cost], [#raw("LinearModel.optimum") · #raw("LinearModel.optimum_avoid")],
  [Spanning trees], [#raw("exists_minCostSpanningTree_with_sum")],
  [Counts and packing], [#raw("CutMargin.count") · #raw("CutMargin.pack")],
  [Linear rank profiles], [#raw("dimensionProfile_bound") · #raw("profile_full_of_coatoms")],
  [Determinants], [#raw("pencil_support_eq_profileImage") · #raw("pencil_profileBound")],
  [Geometry], [#raw("minkowski_bound") · #raw("projectionProfile_bound")],
  [Polynomial support], [#raw("polynomialTwoSided_gap") · #raw("polynomialTwoSided_of_small")],
)
]

The distribution contains 205 Lean files with 18,899 physical lines, including two verification programs. The audit of the 203 proof modules found only propositional extensionality, classical choice and quotient soundness as axioms. Starting with the external libraries alone, the Lean kernel replayed all 2,223 project declarations, including 1,873 theorem declarations.

For Corollary 6.1 Lean verifies the equivalence and the size bound. The operation count is a separate enumeration argument. The geometric interpretations from #refno(6) and the identification of Lorentzian supports from #refno(7) are literature references. The formal results use the explicit chord, linear projection and exchange conditions stated above.

#refs[
[1] A. Schrijver and P. D. Seymour. #link("https://ir.cwi.nl/pub/1609/1609D.pdf")[Spanning trees of different weights]. _DIMACS Series in Discrete Mathematics and Theoretical Computer Science_ *1* (1990), 281–288.

[2] M. DeVos, L. Goddyn and B. Mohar. #link("https://doi.org/10.1016/j.aim.2008.11.003")[A generalization of Kneser’s addition theorem]. _Advances in Mathematics_ *220* (2009), 1531–1548. Conjecture 1.13, numbered 2.5 in the #link("https://www.sfu.ca/~mdevos/papers/capital.pdf")[preprint].

[3] C. Ding. #link("https://doi.org/10.5281/zenodo.25658913")[The Schrijver–Seymour inequality in rank three and bounds in arbitrary rank]. Preprint, 2026. Theorems A and C.

[4] S. Liu, T. Oki and C. Xu. #link("https://arxiv.org/abs/2610.32798")[Proximity theorem and FPT algorithm for minimum group-labeled matroid bases]. arXiv:2610.32798, 2026.

[5] R. Rado. #link("https://doi.org/10.1093/qmath/os-13.1.83")[A theorem on independence relations]. _Quarterly Journal of Mathematics_ *13* (1942), 83–89.

[6] F. Castillo, Y. Cid-Ruiz, B. Li, J. Montaño and N. Zhang. #link("https://arxiv.org/abs/2005.07808")[When are multidegrees positive?] arXiv:2005.07808. Theorems A, C and 6.9.

[7] P. Brändén and J. Huh. #link("https://arxiv.org/abs/1902.03719")[Lorentzian polynomials]. _Annals of Mathematics_ *192* (2020), 821–891. Theorem 2.25.

[8] C. Bachoc, O. Serra and G. Zémor. #link("https://arxiv.org/abs/1510.01354")[Revisiting Kneser’s theorem for field extensions]. arXiv:1510.01354.
]
#v(3pt)
#text(9.2pt,fill:accent)[*Version history.* The #link("https://doi.org/10.5281/zenodo.25656108")[first edition] proved the characteristic-zero and tame bounds. #link("https://doi.org/10.5281/zenodo.25661254")[Version 2] added the two-sided inequality and applications. Version 3 removes the characteristic restriction and adds Theorem 2 and Corollaries 2.1 and 6.1. The #link("https://github.com/dch-and-Elara/math/tree/main/basis-weights")[Lean project] accompanies this revision.]

#text(9.2pt,fill:accent)[*Disclosure.* AI assistants contributed to the mathematical development, drafting and Lean formalization. This expanded preprint has not undergone external peer review.]
