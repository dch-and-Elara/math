#import "style.typ": *
#show: paper.with("10.5281/zenodo.25867899", "Determinant spaces and basis sums", "Determinant spaces and the Schrijver–Seymour inequality for representable matroids", [
We prove two stabilizer inequalities. The first establishes the Schrijver–Seymour bound for basis sums of finite matroids representable over a field of any characteristic. It allows finite nonempty weight lists in an arbitrary abelian group. The second extends the linear Kneser inequality from products of subspaces to spaces of determinants over every finite-degree field extension $L\/K$, including inseparable extensions. If $V$ is a $K$-subspace of $L^r$, $r>=1$, let $D$ be the $K$-span of the determinants of $r$ vectors in $V$ and let $F$ be its stabilizer field. We prove $dim_F D >= dim_F ⟨V⟩_F - r + 1$. A graded rational function field connects the two results, including the case of a finite group whose order is divisible by the characteristic. For finite groups we also recover all attainable sums from small minors in quotients.
])

= Two stabilizer inequalities

We study the number of sums attained by bases of a matroid and the dimension of the space spanned by determinants of vectors in a subspace. The first bound depends on a subgroup of translations, the second on a field of scalars. A grading connects them by giving each attainable sum its own one-dimensional component.

== Basis sums
Let $M$ be a matroid on a finite set $E$, with rank function $r_M$ and rank $r$. Assign to each element $e$ a nonempty finite set $W(e)$ in an additive abelian group $G$. Each basis contributes all sums obtained by choosing a weight independently from each of its elements. Write
$ S = union.big_(B " basis of " M) { sum_(e in B) w_e : w_e in W(e) }, quad
H = { h in G : S+h=S }. $
For a coset $Q in G\/H$, put $E_Q = {e in E : W(e) inter Q != emptyset}$. An element may appear in several such sets. The group $H$ is finite, since translation of a fixed member of $S$ embeds $H$ into $S$.

#th[Theorem 1. The Schrijver–Seymour inequality][
Suppose $M$ is representable over a field. Then
$ |S| >= |H| (1-r+sum_(Q in G\/H) r_M (E_Q)). $ <bound>

]

== Determinant spaces
Fix a finite extension $L slash K$ and write $q=[L:K]$. For a finite-dimensional $K$-subspace $U$ of an $L$-space, put $B(U)={a in L:a U subset.eq U}$. This is an intermediate field. Indeed, a nonzero scalar preserving $U$ acts injectively on it and hence surjectively. The degree $[B(U):K]$ divides both $q$ and $dim_K U$.

#th[Theorem 2. A linear Kneser inequality for determinants][
Let $L slash K$ be any finite extension, possibly inseparable, and let $r>=1$. For a $K$-subspace $V subset.eq L^r$ let $D$ be the $K$-span of $det(v_1,...,v_r)$ with $v_i in V$. Write $D(V)=D$ and put $F=B(D)$. Let $⟨V⟩_F$ be the $F$-linear span of $V$ in $L^r$. Then
$ dim_K D >= dim_K ⟨V⟩_F -(r-1)[F:K]. $ <stabdet>
]

Both spaces in @stabdet are $F$-linear. Dividing by $[F:K]$ gives $dim_F D >= dim_F ⟨V⟩_F -r+1$. In particular, when $F=K$, the determinant space has dimension at least $dim_K V-r+1$.

#pagebreak()
== Relation to earlier sumset bounds

*Basis sums.* For single weights and trivial stabilizer @bound is the conjecture of Schrijver and Seymour [1, Conjecture 4.2]. They proved the prime cyclic case [1, Theorem 2.1]. DeVos, Goddyn and Mohar [2, Conjecture 1.13] gave the stabilizer formulation. Their Theorem 1.14 covers arbitrary matroids when the group order is a product of two primes or the group is cyclic of prime-power order. Theorem 1 allows all abelian groups for every representable matroid.

A free matroid has a single basis, and $r_M (E_Q)$ counts how many lists meet $Q$. With $pi:G arrow.r G\/H$ the quotient map, @bound becomes
$ |S| >= |H| (sum_(e in E) |pi(W(e))| - r + 1), $
the usual iterated sumset bound. The rank in @bound measures what remains of this count when different elements can substitute for one another in a basis.

*Products of subspaces.* Take $V=V_1 times dots times V_r$ with nonzero $K$-subspaces $V_i subset.eq L$. Expansion of the determinant gives one inclusion in $D=⟨V_1 dots V_r⟩_K$, and diagonal matrices give the other. Hence
$ dim_K D >= sum_(i=1)^r dim_K ⟨V_i⟩_F -(r-1)[F:K] >= sum_(i=1)^r dim_K V_i -(r-1)[F:K]. $
For $r=2$ this recovers the linear Kneser theorem of Hou, Leung and Xiang #refno(9) in the separable case, extended to arbitrary field extensions by Bachoc, Serra and Zémor #refno(8).

*Dependent coordinates.* For general $V$, replacing it by the product of its coordinate projections may enlarge the determinant space. For example let $K=FF_2$, $L=FF_4$ and $V={(x,x^2):x in L}$. Both projections are onto $L$, but $x y^2-y x^2$ is fixed by squaring, and it is nonzero for $x=1$ and $y in L without K$. Thus $D=K$ and $F=K$. Since $dim_K V=2$, @stabdet is sharp. Replacing $V$ by $L times L$ would give $D=L$.

== How the two results fit together

*From determinants to sums.* Suppose the labels lie in a finite abelian group $G_0$. Write $[g]$ for a group algebra basis element. If the representing field $k$ has characteristic $p>0$ and $g$ has order $p$, then $([g]-[0])^p=0$ in the group algebra $k[G_0]$. Moreover every multiplicative character into a field of characteristic $p$ takes the value one at $g$. We therefore encode labels by homogeneous elements $u_g$ of a rational function field. Over its degree-zero subfield each degree contributes one independent line. The products $u_g u_h$ and $u_(g+h)$ need only agree up to a nonzero scalar on that line. A determinant on labelled columns then has the degree of their sum whenever those columns form a basis. Sections 3 and 4 turn this observation into a proof of Theorem 1.

*Inside the determinant bound.* After passing to the stabilizer field, the main task is to control all coordinates of a column at once. We pair $L$ with itself by a nonzero linear functional on products. Adjoining the annihilator of $D$ as a new coordinate forces the determinants on $D^perp times V$ into a hyperplane. Section 2 proves the required hyperplane estimate. A maximal frame isolates a space of dimension divisible by $[L:K]$. Varying one frame vector at a time constrains every coefficient of a single lift of scalar multiplication. The critical product argument then puts all those coefficients in the same intermediate field.

*Scope.* Theorems 1 and 2 are independent of the low-rank and arbitrary-rank bounds in #refno(3). We use those bounds for the extensions to general matroids in Corollary 7, for the corresponding low-rank or low-corank alternatives in Section 7, and for the polynomial supports in Theorem 16. Corollary 8 on small minors uses the representable case and Proposition 6.

#pagebreak()
= Proof of the determinant inequality

Throughout this proof of Theorem 2 dimensions are over $K$ unless otherwise indicated.

== Critical products

Let $W$ be a finite-dimensional $K$-subspace of an $L$-space, with $q$ dividing $N=dim_K W$. Put $B=B(W)$ and $b=[B:K]$. We claim that for $K$-spaces $H subset.eq W$ and $J subset.eq L$,
$ J H subset.eq W, quad dim H + dim J >= N+b quad ==> quad J subset.eq B. $ <critical>
Products of spaces denote spans of products. If $H=W$ the claim follows immediately. Otherwise choose a pair $(X,A)$ with $X$ proper in $W$, $A X subset.eq W$, $dim X+dim A>=N+b$ and $dim X$ maximal. Such a pair exists if the remaining case occurs.

Let $P=K(A)$ and $f=[P:K]$. Then $f>=dim A>b$ and $f ∣ N$. The $K$-algebra generated by $A$ is a finite-dimensional domain, hence a field. Thus $K[A]=P$, and any $A$-invariant $K$-space is $P$-invariant. Since $b>=1$, we have $dim X>=N+b-f>N-f$. If $A X subset.eq X$, then $P subset.eq B(X)$, so $f ∣ dim X$, impossible since $N-f<dim X<N$. Thus take $x in X$ with $A x$ not contained in $X$. Set
$ Y=X+A x, quad C={a in A:a x in X}. $
Rank–nullity modulo $X$ gives $dim Y+dim C=dim X+dim A$. Also $C Y subset.eq W$ since $C A x=A C x subset.eq A X$. Thus $Y=W$ by maximality. Now $Z=X+P x$ contains $W$ and is stable under $A$, since $A X subset.eq W$ and $A P x subset.eq P x$. Hence $f ∣ dim Z$. But $N<=dim Z<=dim X+f<N+f$, so $Z=W$. This forces $P subset.eq B$, contradicting $f>b$ and proving @critical.

We need the following consequence. Suppose functions $g,f:W arrow.r L$ satisfy
$ g(v) w - f(w) v in W quad (v,w in W). $ <cross>
Then both functions take values in $B$. To see this, let $R_f$ consist of pairs $(v,a) in W times L$ with $a w-f(w)v in W$ for all $w in W$. This is a $K$-space, even without assuming linearity of $f,g$. Its projection onto $W$ is surjective and has kernel $0 times B$. Write $J_f$ for the image under projection to $L$ and $H_f={v:(v,0) in R_f}$. Thus
$ dim J_f+dim H_f=N+b. $
Interchanging the variables gives the same identity with $g$. We have $J_f H_g subset.eq W$, because $x in H_g$ implies $g(v)x in W$, hence $f(x)v in W$ by @cross and then $a x in W$ for $(v,a) in R_f$. If $dim H_g>=dim H_f$, apply @critical to $H_g,J_f$. This puts $g(W)$ in $B$, and @cross gives $f(W) subset.eq B$ as well. The other case follows by symmetry.

== A maximal frame

Assume for now that $K$ is infinite. We use a rank observation. For two linear maps $A,C$ between finite-dimensional $K$-spaces, the rank of $A+t C$ is at least that of $A$ outside a finite set of $t in K$, by a nonvanishing minor. If it is also at most that of $A$ outside a finite set, then $C(ker A) subset.eq "im" A$. Indeed, if $A z=0$ and $C z$ lies outside the image, append $C z$ to images $A y_i$ forming a basis. The resulting family remains independent for all but finitely many $t in K$ on replacing $A y_i$ by $(A+t C)y_i$. For $t!=0$ its last vector is $(A+t C)(z/t)$, a contradiction.

We first prove a hyperplane estimate in a form that only needs a test $K$-subspace $D_0 subset.eq L$ containing all determinants from $V$. Suppose $q>1$ and
$ c det(V,...,V) subset.eq D_0 quad ==> quad c in K. $ <test>
We show $dim V<=q+r-2$. This is immediate if $dim V<q$. Otherwise choose the largest integer $j>=0$ for which some frame $x=(x_1,...,x_j) in V^j$ satisfies
$ W=V+sum_(i=1)^j L x_i, quad dim W >= (j+1) q. $ <layer>
Here $j<r$ by the ambient dimension. Maximize $dim W$ among frames of this length. Denote by $A_x:L^j arrow.r L^r slash V$ the map $a arrow.r.bar sum_i a_i x_i$ modulo $V$, so $dim W=dim V+"rank" A_x$.

In fact $dim W=(j+1)q$. Choose $v in V$ maximizing the rank of $a arrow.r.bar a v$ modulo $W$, for $a in L$. Put $W'=W+L v$. The kernel of this map lies in $B(W')$. Indeed, varying $v$ along $w in V$ in the rank observation gives $a w in W'$ for every kernel element $a$, and the $L$-span of the frame and $v$ is already stable. Thus, with $b'=[B(W'):K]$,
$ dim W+q-dim W' <= b'. $
By maximality of $j$, $dim W'<(j+2)q$. Both dimensions in this strict inequality are divisible by $b'$, so $dim W'<=(j+2)q-b'$. Combining the inequalities proves the equality.

== Simultaneous lifting

Among the maximizing frames choose one also maximizing the rank of the following $K$-linear map, depending affinely on $x$,
$ (c,f) arrow.r.bar (w arrow.r.bar c w - sum_k f_k(w)x_k mod V), $ <lift>
where $c in L$ and $f:V arrow.r L^j$ is $K$-linear. Write $B=B(W)$. For each $c in B$ there is a lift $f$ making @lift zero. Choose coefficients on a basis of $V$ and extend linearly.

Vary the $i$th column by $t v$, $v in V$. Outside a finite set, $A_x$ retains its maximal rank, so the rank of @lift cannot increase. Its direction on $(c,f)$ is $w arrow.r.bar -f_i(w)v$ modulo $V$. By the rank observation this direction lies in the image of @lift. Thus for each $v in V$, some $d(v) in L$ satisfies
$ f_i(w)v-d(v)w in W quad (w in V). $
For each $z in W$ choose $u(z) in V$ with $z-u(z) in sum_k L x_k$, taking $u(z)=z$ on $V$. The functions $f_i compose u$ and $d compose u$ satisfy the same relation on $W$, since the error terms lie in $sum_k L x_k$. As $q ∣ dim W$, the conclusion following @cross shows that $f_i(w) in B$ for all $w$. All slots belong to the same lift, so
$ B V subset.eq V+sum_k B x_k. $ <improve>

We claim that $B det(V,...,V) subset.eq D_0$. Induct on the number of slots whose entries are outside the finite set of frame vectors. If all entries are in that set, the determinant vanishes since $j<r$. Otherwise move a scalar of $B$ into one outside slot. By @improve the term with a vector of $V$ is in $D_0$. Each other term has a coefficient in $B$ and one fewer outside slot, so induction applies. This proves the claim and @test yields $B=K$.

In particular $W$ is proper since $q>1$, whence $j<=r-2$. Varying each slot of $A_x$ in the same way shows that if $a in ker A_x$, then $a_i V subset.eq W$. Since $sum_k L x_k$ is stable under all of $L$, this gives $a_i W subset.eq W$ and hence $a_i in B=K$. Thus $dim ker A_x<=j$ and $dim V<=dim W-j q+j=q+j<=q+r-2$.

== From a hyperplane to the stabilizer field

If $D={0}$, the $L$-span of $V$ has dimension at most $r-1$, for otherwise $V$ would contain an $L$-basis. Then $F=L$ and @stabdet follows. Assume henceforth that $D!={0}$.

First suppose that $B(D)=K$ and $K$ is infinite. If $q=1$ the bound $dim V<=dim D+r-1$ follows from $dim V<=r$ and the fact that equality forces $D=L$. For $q>1$ take a nonzero $K$-linear functional $lambda:L arrow.r K$. The pairing $(a,b) arrow.r.bar lambda(a b)$ is nondegenerate since multiplication by a nonzero element is bijective. Put $T=D^perp$. Every determinant on $T times V subset.eq L^(r+1)$ lies in $ker lambda$, by expansion along the first coordinate. If a scalar $c$ takes all these determinants into $ker lambda$, testing a vector in $T times 0$ and $r$ vectors in $0 times V$ gives $c D subset.eq T^perp=D$. Thus @test holds. The estimate gives $dim V + q - dim D <= q + r - 1$.

Still assuming $B(D)=K$, for finite $K$ pass to $L(t) slash K(t)$. A $K$-basis of $L$ remains a basis there. Independence follows by clearing denominators and comparing coefficients, and the span is a finite-dimensional domain containing $L$ and $K(t)$, hence a field. The same coefficient argument preserves dimensions of the extended spaces $V,D$. Multilinearity gives exactly the extension of $D$ as determinant span. If a rational function stabilizes that span, multiply it by a common nonzero denominator in $K[t]$ for its coordinates and the coordinates of its products with a basis of $D$. Every coefficient of the resulting polynomial in $L[t]$ stabilizes $D$, so belongs to $K$. The extended stabilizer is therefore $K(t)$. Applying the infinite-field case proves the same bound.

Finally take $F=B(D)$ as base field and replace $V$ by its $F$-span. Multilinearity and $F D=D$ leave the determinant space unchanged. Multiplying the resulting bound by $[F:K]$ gives @stabdet. #qed

= Single weights in a finite group

Suppose $G_0$ is a finite abelian group and the columns $v_e in k^r$ represent our matroid over an arbitrary field $k$, with $r>0$. The columns span $k^r$ since the matroid has rank $r$. Let $w:E arrow.r G_0$ be single weights and let $T$ be the set of basis sums, with trivial stabilizer. We prove
$ |T| >= 1-r+sum_(g in G_0) r_M(w^(-1)(g)). $ <finite>

Give a variable $X_g$ to each $g in G_0$ and grade $k[X_g:g in G_0]$ by $deg X_g=g$. Let $L$ be its fraction field and $K$ the subfield of fractions whose numerator and denominator are homogeneous of degree zero. Put $u_g=X_g$. Then $u_g u_h$ is a nonzero $K$-multiple of $u_(g+h)$, since multiplying numerator and denominator of their ratio by $X_(-(g+h))$ makes both degrees zero. The $u_g$ are independent over $K$ by clearing denominators and separating homogeneous components. Every homogeneous polynomial of degree $g$ is in $K u_g$ by the same ratio argument. Their span therefore contains the polynomial ring and is a finite-dimensional domain over $K$, hence equals $L$. This construction works when the characteristic divides $|G_0|$.

Let $V$ be the $K$-span of $u_(w(e)) v_e$ in $L^r$. Independence of the symbols separates the columns by label, and extending $k$ to $K$ preserves ranks by minors. Thus
$ dim_K V=sum_g r_M(w^(-1)(g)), quad D(V)=⨁_(s in T) K u_s. $
The second equality follows by expanding determinants on generating columns. The product of column symbols is a $K^*$-multiple of the symbol of their sum. The other factor is nonzero exactly for a basis. If $c=sum_g c_g u_g$ stabilizes $D(V)$, multiplication by $u_s$ takes distinct summands to distinct degrees. Every $g$ with $c_g!=0$ must satisfy $g+T subset.eq T$, so $g=0$. Since $K u_0=K$, Theorem 2 proves @finite.

= From arbitrary lists to the finite case

#proof #emph[of Theorem 1.] For $r=0$ the only basis is empty, $S={0}$, and the bound is exact. Assume $r>0$ and discard loops. They contribute no rank to any $E_Q$.

*Quotient and translate.* Let $pi:G arrow.r G\/H$ be the quotient map. Denote the set of projected labels on nonloops by $Lambda$ and let $Gamma=⟨Lambda-Lambda⟩$. Put $S_0=pi(S)$. It has trivial stabilizer because $S$ is a union of whole $H$‑cosets and $H$ is its full stabilizer. Choose $lambda_0 in Lambda$. Subtract $lambda_0$ from every projected label. All new labels belong to $Gamma$ and the resulting basis sums form $T=S_0-r lambda_0$, still aperiodic. In particular $|S|=|H| |T|$.

*Replace lists by parallel columns.* For each element make one copy of its representing column for every distinct translated label in its list. Denote the resulting matroid by $N$ and the single label map by $w$. A basis uses at most one copy of any element and projects to an original basis. Conversely, every admissible choice on an original basis lifts. Thus the sums form $T$, and the fibre of $g$ has rank $r_M (E_(g+lambda_0))$.

*Keep periods under control.* Write the finitely generated group $Gamma$ as $A_0 ⊕ ZZ^b$, with $A_0$ finite. Choose a positive integer $L$ larger than every absolute difference of free coordinates between members of
$ J=w(E(N)) union T union (T+(T-T)). $
Reduction on the free coordinates gives a homomorphism
$ rho: Gamma arrow.r G_0=A_0 ⊕ (ZZ\/L ZZ)^b $
injective on $J$.

To see why the third set in $J$ is needed, let $h$ stabilize $rho(T)$. Fix $t_0 in T$ and write $h=rho(t)-rho(t_0)$ for some $t in T$. For every $s in T$ the image of $s+t-t_0$ lies in $rho(T)$. Injectivity on $J$ implies $s+t-t_0 in T$. Thus $t-t_0$ stabilizes $T$, forcing $t=t_0$ and $h=0$. Injectivity on labels preserves the fibre ranks. Applying @finite to $rho compose w$ and multiplying by $|H|$ proves @bound. #qed

== Arbitrary relabellings over a prime field

#th[Corollary 3. Relabelling a vector space][
Let $p$ be prime, let $r>=1$ and let $G$ be #emph[any] abelian group of order $p^r$. Assign distinct elements of $G$ to the nonzero vectors of $FF_p^r$ in any order. The sums on vector-space bases miss at most $r$ elements of $G$. If any element is missed, the stabilizer is trivial.
]

#proof Give the unused label to the zero vector, a loop. Let $|H|=p^h$ and $m=[G:H]=p^(r-h)$. The preimage of each coset has $p^h$ vectors, so its rank is at least $h$. A preimage missing the loop has rank at least $h+1$, because a subspace of dimension $h$ has exactly $p^h$ elements and includes zero. Hence @bound gives
$ |S| >= p^h (m(h+1)-r). $
If $h=0$ this gives $|S|>=|G|-r$. If $h>=1$, then $m>=1+(r-h)$ and $(1+r-h)h-r=(h-1)(r-h)>=0$. Thus $m h>=r$ and $S=G$. #qed

For $p=2$ the nonzero columns are the points of $op("PG")(r-1,2)$. For odd $p$ we keep all nonzero scalar multiples, each with its own label. The result allows both cyclic and elementary abelian label groups, with no compatibility between the bijection and addition.

== Information sets of linear codes

Let $A$ be a full-row-rank generator matrix for a linear code $cal(C)$ of dimension $r$ over a finite field. Its information sets are precisely the $r$-subsets of columns on which the restriction map of the code is bijective. They index the nonsingular maximal minors of a full-row-rank generator matrix. Thus for list-labelled coordinates the number of attainable sums on information sets is at least
$ |H| (1-r+sum_(Q in G\/H) dim pi_(E_Q)(cal(C))), $
where $pi_J$ denotes puncturing the code $cal(C)$ to coordinates in $J$. Indeed, the dimension of that image is the column rank on $J$. In particular the formula applies to a binary code with labels in a binary vector space. Section 5 gives a second bound using the complementary coordinate sets.

= The two sides of a colour count

Let $K<=G$. Call the elements of $G\/K$ colours. For a colour $C$, let $u_C$ and $l_C$ be the largest and smallest number of times that $C$ occurs in a labelled basis. In addition to $E_C$, write $E_(overline(C))={e: W(e) without C != emptyset}$. These two sets may overlap. An independent set of maximum size in either one extends to a basis, so
$ u_C=r_M (E_C), quad l_C=r-r_M (E_(overline(C))). $ <extrema>
Define
$ U(K)=sum_C u_C-r, quad V(K)=r-sum_C l_C, quad D(K)=max{U(K),V(K)}. $ <profile>
Both excesses are nonnegative. The sum $U(K)+V(K)$ is the sum of the ranges $u_C-l_C$. Theorem 1 gives the contribution from $U(H)$.

#th[Theorem 4. Two-sided list bound][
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

#th[Theorem 5. Block bound][
Suppose each block is representable over a field, which may depend on the block. Then
$ |S| >= |H|(1+sum_i D_i (H)). $ <blocks>

]

#proof Each $T_i$ is aperiodic, since a period of a summand is a period of the sum $T=sum_i T_i$. Apply Theorem 4 in $Q$ to each one. The aperiodic sumset inequality of Kneser gives $|T|>=1+sum_i (|T_i|-1)$, proving @blocks. The sumset inequality also follows by applying Theorem 1 to a free matroid with lists $T_i$. #qed

For example, take a three-element circuit with three distinct labels and its dual with three distinct labels, using disjoint coordinate factors of the label group. In the circuit the two excesses are $1,2$ and in its dual they are $2,1$. If the labels in each factor are $0,1,2$ in $ZZ$, each summand has three consecutive sums, and the total set of nine sums is aperiodic. The separate choices in @blocks give five, whereas a single global choice gives four.

== Removing forced occurrences

Let $N$ be any finite matroid with one colour per element in an abelian group $Q$. Let $T$ be its set of basis sums, and let $u_C,l_C$ be the maximum and minimum counts of colour $C$ on a basis. Write $U=sum_C u_C-r(N)$ and $V=r(N)-sum_C l_C$. We impose no condition on the stabilizer of $T$ or on representability.

#th[Proposition 6. A minor of rank $V$ and corank $U$][
There is a deletion followed by a contraction of $N$ with rank $V$ and corank $U$. Every colour class is independent in both the minor and its dual. Its colour-count vectors are precisely $x-l$, where $x$ runs over the original vectors and $l=(l_C)_C$. In particular the new sumset is a translate of $T$.
]

#proof In each colour class keep a basis of its restriction and delete the other elements. This preserves all feasible count vectors. Indeed, for a deleted $e$ in a basis $B$, the retained elements of its colour span $e$, so at least one of them is outside the closure of $B without {e}$. Replace $e$ by that element and repeat. The class sizes are now $u_C$.

Dualize, so the count vectors become $u-x$. Repeat the deletion in each class, now keeping $u_C-l_C$ elements. Dualizing back gives the vectors $(u-l)-(u-x)=x-l$. This second operation in the original orientation is a contraction. The final size is $U+V$ and the rank is $r(N)-sum_C l_C=V$. Each class of size $u_C-l_C$ can be filled or avoided, giving both independence statements. #qed

We return to the lists on $M$ and their copies in $Q=G\/H$, so $T$ is aperiodic, $U=U(H)$ and $V=V(H)$. We use two consequences of #refno(3). For a finite matroid of rank $s$ with single weights in an abelian group $Q$, let $a$ denote the sum of the weight-class ranks minus $s$. Assume that the set $Y$ of basis sums is aperiodic. Theorem A of #refno(3) gives $|Y|>=1+a$ for $s<=3$. In any rank, Theorem C gives $|Y|>=1+min{a,p(p+1)}$ for every integer $p>=2$ for which multiplication by $(p-1)!$ is injective on $Q$. Both results allow lists, but singleton lists suffice here.

#th[Corollary 7. Arbitrary matroids][
For any finite matroid, @two holds if $min{U,V}<=3$. For every integer $p>=2$ such that multiplication by $(p-1)!$ is injective on $Q$ one has
$ |T| >= 1+min{D(H),p(p+1)}. $ <gap>
]

#proof The reduction in Proposition 6 translates the sums, and duality reflects and translates them, so aperiodicity persists. Under the first hypothesis, the minor or its dual has rank at most three. Each colour class on that side is independent, so $a$ equals its corank, namely $max{U,V}$. Apply Theorem A. For @gap apply Theorem C to $N$ and $N^*$, with $a=U$ and $a=V$ respectively, and take the larger bound. #qed

The choice $p=2$ is unconditional. Thus a failure of @two requires $min{U,V}>=4$ and $max{U,V}>=7$, so the minor in Proposition 6 must have at least eleven elements. A block satisfying the small-parameter condition of Corollary 7 can be used in Theorem 5 without any field assumption.

== Recovering every attainable sum

Suppose $G$ is finite. For a proper subgroup $K$ put $m_K=[G:K]$ and let $pi_K:G arrow.r G\/K$ be the quotient map. Retain exactly the subgroups for which $D(K)<=m_K-2$. This test uses only the ranks in @extrema.

#th[Corollary 8. Small minors in quotients][
Suppose $M$ is representable over a field. For each retained $K$, form the matroid of copies for $pi_K(W)$ and apply Proposition 6. The resulting minor $N_K$ has at most $2(m_K-2)$ elements. Write $S_K$ for its basis sums and $t_K=-sum_C l_C C$ in $G\/K$. For every $g in G$,
$ g in S quad <==> quad t_K+pi_K(g) in S_K " for every retained " K. $
]

#proof In each retained quotient Proposition 6 gives $S_K=t_K+pi_K(S)$ and size $U(K)+V(K)<=2(m_K-2)$ for the ground set. This proves the forward implication. Conversely, if $g in.not S$, the whole coset $g+H$ is missing. Thus $H$ is proper and @two gives
$ 1+D(H)<=|pi_H(S)|<=m_H-1. $
The subgroup $H$ is retained and its test fails. #qed

The tests require no advance knowledge of $H$. If no subgroup is retained, every target occurs. Suppose we are given an addition table for $G$, explicit lists and a rank oracle for $M$. The following procedure computes the entire set $S$ in $O(4^n)$ operations up to a polynomial factor in the input size, where $n=|G|$.

Enumerate subgroups by testing subsets of $G$ and compute @extrema. For each retained quotient let $N$ be its matroid of copies. Compute ranks in $N$ by projecting sets of copies to $M$. Greedy selection in each colour class, first in $N$ and then in the dual of the restriction, uses only this oracle and the dual rank formula. If $E_1$ survives the first deletion and $D$ is then contracted, a set $A subset.eq E_1 without D$ is a basis of $N_K$ exactly when
$ |A|=V(K) quad "and" quad r_N(A union D)=r_N(D)+|A|. $
This follows from the contraction rank formula and Proposition 6. Enumerate these bases to find $S_K$ and intersect the inverse images of $S_K-t_K$ under $pi_K$. For the trivial subgroup there are at most $4^n$ subsets to test in its minor. Each nontrivial subgroup has index at most $n/2$, so at most $2^n$ subsets suffice for each of at most $2^n$ such subgroups.

= Prescribed sums at minimum cost

Give each element a cost $c(e)$ in a linearly ordered abelian group. Let $S_"opt"$ be the label sums obtained by the bases of globally minimum cost. For each distinct cost $t$ let $F_t$ and $F_(<t)$ be the sets of elements of cost at most $t$ and strictly below $t$. Put
$ M_t=(M|F_t) slash F_(<t), quad D_c (K)=sum_t D_(M_t) (K). $
Use the inherited lists. For every $A subset.eq E$, the layer rank is
$ r_(M_t) (A)=r_M (F_(<t) union (A inter F_t))-r_M (F_(<t)). $

#th[Theorem 9. The optimal face][
Write $H_o="stab"(S_"opt")$. If $M$ is representable over a field, then
$ |S_"opt"| >= |H_o| (1+D_c (H_o)). $ <opt>
This also holds if every layer has rank at most three or, for single weights, rank or corank at most three. In each case, for finite $G$ every target occurs at minimum cost whenever
$ 1+D_c (K)>=[G:K] quad "for every proper subgroup" K<G. $ <optall>
]

#proof List the costs as $t_1<dots<t_m$. On a nonempty ground set the cost of a basis $B$ is
$ r t_m - sum_(j=1)^(m-1) (t_(j+1)-t_j) |B inter F_(t_j)|. $
Extending a basis along the prefixes maximizes every prefix count simultaneously. All gaps are positive, so optimality is equivalent to attaining each prefix rank. By contraction this amounts to choosing layer bases independently. Thus $S_"opt"$ is the sum of the layer sumsets, also for $E=emptyset$. For representable $M$ apply Theorem 5, since restriction and contraction preserve representability. In the other cases work in the common quotient by $H_o$. Each projected layer sumset is aperiodic. Its lower excess is at most the layer rank, and for single weights its upper excess is at most the layer corank. Apply Corollary 7 in each layer and add the bounds as in Theorem 5. If $H_o$ is proper, @optall and @opt force every $H_o$-coset to occur. If $H_o=G$ the claim follows from nonemptiness. #qed

== Several allowed values

For a forbidden set $F subset.eq G$ let $b_K (F)$ count the $K$-cosets contained in $F$. The unrestricted minimum cost may be attained at many distinct sums outside $F$.

#th[Corollary 10. Avoiding forbidden values][
In the setting of Theorem 9 with $G$ finite, at least $u$ distinct sums outside $F$ occur at minimum cost if $u$ is a nonnegative integer and, for every $K<=G$,
$ max{1+D_c (K)-b_K (F), |K|(1+D_c (K))-|F|}>=u. $
]

#proof Use $K=H_o$. At least $1+D_c (K)$ cosets occur. Each that is not wholly forbidden contributes at least one allowed point. Alternatively count all points in those cosets and subtract $|F|$. #qed

The optimal-face criterion asks when the unconstrained minimum already realizes the requested labels. For single labels and a finite forbidden set, the proximity theorem of Liu, Oki and Xu #refno(4) concerns the number of exchanges needed to reach a minimum-cost avoiding basis when a change of basis is required.

== Minimum spanning trees

For a connected graph the layers are obtained by contracting the cheaper edges and retaining the edges of the current cost. A basis in the graphic matroid is a connected set of $|V|-1$ edges. Thus @optall gives a sufficient condition for every target to occur on a minimum spanning tree. Rank queries use only the number of components of a subgraph, as in Corollary 12. The test needs no prior knowledge of the stabilizer of the optimal sums.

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

#th[Theorem 11. Multiplicity and packing][
Suppose $M$ is representable over a field, $r>=|G|-1$, and $b>=0$ is an integer. For each maximal proper subgroup of $G$ and each of its cosets $C$, suppose that $E_(overline(C))$ still has rank $r$ after deletion of at most $b$ elements. Then the system is $b$-robust. In particular, for every $s in G$,
$ N_s >= max{ b+1, ceil(binom(m,b) / binom(m-r,b)) }. $ <multi>
It follows that $m^b<=N_s (m-r)^b$, with $0^0=1$. Every ordered list of $1+floor(b/r)$ targets, with repetitions allowed, has realizations on pairwise disjoint bases.
]

#proof After deleting $Z$, $|Z|<=b$, the remaining matroid has rank $r$. Each coset of a proper subgroup lies in a coset of a maximal proper subgroup, hence can be avoided completely by some surviving labelled basis. For every proper $K$ all lower counts in @extrema vanish. Thus $V(K)=r$. If the remaining sums had proper stabilizer $K$, Theorem 4 would give at least $1+r>=|G|>=[G:K]$ occupied cosets, forcing full coverage. This proves robustness.

Since $r>0$, selecting one element per realizing basis gives a hitting set of size at most $N_s$. Robustness forces its size to exceed $b$. Also $b<=m-r$, since at least $r$ elements must survive. Count pairs $(Z,B)$ where $|Z|=b$ and $B$ realizes $s$ and avoids $Z$. Each $Z$ occurs at least once. Each such $B$ occurs exactly $binom(m-r,b)$ times. This proves @multi. For $b>0$, each factor $(m-j) slash (m-r-j)$ in the ratio, $0<=j<b$, is at least $m slash (m-r)$. For $b=0$ the ratio is one. Finally choose the bases in order, deleting each one's elements before the next choice. At most $b$ elements have been deleted before the last step. #qed

#tag[An alternative for single labels.] Let $M$ be representable over a field, with positive rank and a single weight per element. Suppose every deletion of at most $b$ elements preserves rank. The conclusions of Theorem 11 hold if, for each proper $K$ of index $q$,
$ 1+max{U(K)-b, V(K)-(q-1)b}>=q. $
Indeed, deleting one element can decrease the upper count only in its own colour and by at most one. The lower count can increase only in the other $q-1$ colours, by at most one in each. Apply Theorem 4 to the surviving matroid and use the same counting argument.

== A test on cuts

#th[Corollary 12. A cut condition][
Let a connected graph have $n>=|G|$ vertices and $m$ edges. For every nontrivial cut and every coset $C$ of a maximal proper subgroup, suppose at least $b+1$ crossing edges each admit a label outside $C$. Then @multi holds for spanning trees with $r=n-1$, and any $1+floor(b/(n-1))$ prescribed targets have edge-disjoint spanning trees.
]

#proof For any fixed $C$, the edges admitting a label outside $C$ meet every cut even after $b$ deletions. They therefore span the graphic matroid. For completeness, orient the edges and represent them by the differences of the endpoint unit vectors over $QQ$. The left kernel on a selected edge set consists of the functions constant on its connected components. Hence its rank is $n$ minus the number of components, including isolated vertices. Theorem 11 applies. #qed

For $b=0$ and single weights the test says precisely that the differences of the labels on each cut generate $G$. Indeed, containment in a proper coset is equivalent to containment of the differences in a proper subgroup. This is a sufficient test for all targets, including zero.

= Group gradings of rank profiles

Take $NN={0,1,...}$. Let $I$ be a finite index set, $V_i$ a family of subspaces in a finite-dimensional vector space over an arbitrary field, and $w_i in G$. Put $f(J)=dim sum_(i in J)V_i$ and $d=f(I)$. Consider
$ cal(B)(f) = {a in NN^I: a(I)=d, a(J)<=f(J) " for every " J subset.eq I}, quad a(J)=sum_(i in J) a_i. $
Let $S_f={sum_i a_i w_i : a in cal(B)(f)}$. For $K<=G$ and $C in G\/K$ write $J_C={i:w_i in C}$ and set
$ D_f (K)=max{sum_C f(J_C)-d, d-sum_C (d-f(I without J_C))}. $ <dim>
Only colours that occur among the labels need be included.

#th[Theorem 13. Linear rank profiles][
With $H="stab"(S_f)$,
$ |S_f| >= |H|(1+D_f (H)). $ <geom>
If $G$ is finite and a value is missing, then $D_f (K)<=[G:K]-2$ for some proper $K$. If $G$ is finite, $d>=|G|-1$ and $f(I without J_C)=d$ for every coset of every maximal proper subgroup, then $S_f=G$.
]

#proof Choose a basis of each $V_i$ and concatenate these column families, retaining their indices. Every column basis gives an element of $cal(B)(f)$. Conversely, for a given $a in cal(B)(f)$, request $a_i$ distinct representatives from the columns of $V_i$. Any subfamily of requests involving groups $J$ has at most $a(J)$ members. The union of its candidate sets has rank $f(J)$. Rado's independent representative theorem #refno(5) gives a column basis realizing $a$. The extremes on a group $J_C$ are $f(J_C)$ and $d-f(I without J_C)$ by @extrema. This proves @geom by Theorem 4. For a missing value take $K=H$, since at least one coset is absent. For the last assertion enlarge each proper coset to a maximal one and argue as in Theorem 11 with $b=0$. #qed

== Positive semidefinite pencils

Write $[g]$ for the formal symbol of $g$ in the group algebra. For $G=ZZ^m$ these are Laurent monomials. For finite $G$ the symbols are indexed directly by group elements.

#th[Theorem 14. Determinant support][
Let $A_i$ be real symmetric or complex Hermitian positive semidefinite matrices of order $d$ with positive definite sum. Put
$ P=det(sum_i [w_i] A_i), quad f(J)="rank"(sum_(i in J) A_i). $
Then $"supp"(P)=S_f$ and @geom holds for this support.
]

#proof Factor $A_i=X_i X_i^*$ and concatenate the $X_i$ into $X$. Give each column of $X_i$ weight $w_i$. Cauchy–Binet over the group algebra gives
$ P=sum_(B: |B|=d) |det X_B|^2 [sum_(e in B) w(e)]. $ <gram>
Here the matrix in the determinant is $X "diag"([w(e)]) X^*$. The coefficient in @gram is a sum of nonnegative real numbers, so identifying equal group values loses no support. For each $J$ the columns in the corresponding blocks have rank $f(J)$ because a matrix and its product with its adjoint have the same rank. The count vectors of nonzero minors are exactly $cal(B)(f)$ by the proof of Theorem 13. #qed

Equal exponent classes can cancel for other matrix products. For example $(1,1) "diag"([g],[g])(1,-1)^"T"=0$. Positive semidefiniteness gives a concrete condition excluding such cancellation.

== Chords and projections

For nonempty sets $A_i$ in a finite-dimensional real space, let $f(J)$ be the affine dimension of their Minkowski sum over $J$. Allow the empty sum to be the origin. For a second construction, let $pi_i:U arrow.r U_i$ be linear maps over an arbitrary field, with all spaces finite-dimensional. Take $f(J)$ to be the rank of the joint map $pi_J=(pi_i)_(i in J)$. The characteristic-zero restriction in the application to multidegrees below enters only through the representation of a geometric rank function.

#th[Corollary 15. Chords and projections][
Both functions satisfy the conclusions of Theorem 13. In the first construction $cal(B)(f)$ consists exactly of the vectors $a$ of total size $d$ for which one can simultaneously choose $a_i$ chords $x-y$, $x,y in A_i$, to form a linearly independent family.
]

#proof The direction space of a Minkowski sum is the sum of the direction spaces. Subtracting two sums proves one inclusion. Fixing all entries but one proves the other. Choose a basis from the actual differences in each direction space and use the independent representative argument of Theorem 13. For projections use the subspaces $"im"(pi_i^*)$ in $U^*$. A functional on a finite product is a sum of coordinate functionals, so $sum_(i in J) "im"(pi_i^*)="im"(pi_J^*)$. The latter has dimension $"rank"(pi_J^*)="rank"(pi_J)=f(J)$ over any field. #qed

#pagebreak()
== Geometric interpretation of the indices

Let $A_i$ be nonempty compact convex sets in $RR^d$ with full-dimensional sum. In $"vol"_d (sum_i x_i A_i)$ for $x_i>=0$, the coefficient at $a$ of total degree $d$ is the mixed volume with multiplicities $a_i$ times the positive multinomial coefficient. By #refno(6), Theorem 6.9, it is positive exactly when $a(J)<=f(J)$ for every $J$, with $f$ the affine dimension of the partial sum. Thus its indices are precisely $cal(B)(f)$, and grouping them gives the same support as grouping the independent chords.

For an irreducible multiprojective variety $X$ over an algebraically closed field of characteristic zero, use the convention in which $a_i$ is the number of hyperplanes imposed in factor $i$. For $a(I)=dim X$, Theorem A of #refno(6) gives exactly the inequalities of $cal(B)(f)$ with $f(J)=dim pi_J (X)$. Irreducibility lets us use the same component for every $J$. Theorem C of #refno(6) supplies a linear representation of this rank function in characteristic zero, so Theorem 13 applies.

= Beyond linear rank profiles

Let $P$ be a nonzero homogeneous polynomial of degree $d$ in finitely many variables $x_i$, with nonnegative real coefficients. Write $F$ for its exponent support. Suppose that whenever $a,b in F$ and $a_i>b_i$, some $j$ with $a_j<b_j$ satisfies $a-e_i+e_j in F$. This is the exchange property of an M-convex support. It holds for nonzero Lorentzian polynomials by Brändén and Huh #refno(7), Theorem 2.25. This use of the support theorem requires no linear representation.

Give $x_i$ the weight $w_i in G$ and let $S$ be the support after substituting $x_i=[w_i]$. Nonnegativity gives $S={sum_i a_i w_i:a in F}$. For $H="stab"(S)$ and each $C in G\/H$, take $u_C$ and $l_C$ to be the extrema of $a(J_C)$ over $F$. Define $U,V,D$ by @profile with $r=d$.

#th[Theorem 16. Graded support][
Let $p>=2$ be an integer. If multiplication by $(p-1)!$ is injective on $G\/H$, then
$ |S|>=|H|(1+min{D(H),p(p+1)}). $
Taking $p=2$ gives the unconditional cutoff six. The full bound $|S|>=|H|(1+D(H))$ holds if $min{U(H),V(H)}<=3$ or if $G$ is torsion-free.
]

#proof Make $d$ copies of each variable and declare a set to be a basis when its count vector belongs to $F$. Every vector occurs since each coordinate is at most $d$. To check basis exchange, remove a copy of $i$ belonging to the first basis but not the second. If the first count at $i$ is no larger than the second, another copy of $i$ can be inserted from the second basis. Otherwise use the exchange property to find $j$ with a larger second count and insert a copy of $j$ from the difference. Thus we have a matroid, and the count extrema are precisely those for its single-weight bases. Apply Corollary 7. For torsion-free $G$, $H$ is trivial and $p$ can be taken arbitrarily large. #qed

#pagebreak()
= Formal verification

The #link("https://github.com/dch-and-Elara/math/tree/bc3dae406392bbe8863bba177a58d6412d6c1483/basis-weights/formal")[proof distribution] is in #raw("dch-and-Elara/math"), directory #raw("basis-weights/formal"), at commit #raw("bc3dae406392bbe8863bba177a58d6412d6c1483"). It uses Lean 4.37.1 and the matching Mathlib release. The identifiers below refer to that revision. The numbering follows this paper.

#block(inset:(y:2pt))[
#set text(size:9.6pt)
#show raw: set text(size:8.7pt)
#table(columns:(1.1fr,2.6fr), inset:(x:6pt,y:3.6pt), stroke:none,
  fill: (_, row) => if row == 0 {ink} else if calc.odd(row) {rgb("#eff4f5")},
  table.header(text(white,weight:"semibold")[Result], text(white,weight:"semibold")[Lean declaration]),
  [1 · Matrices], [#raw("Journal.Weights.schrijverSeymour_matrix_all_fields")],
  [2 · Determinants], [#raw("Wild.stability")],
  [§1.3 · Sharp example], [#raw("DeterminantExample.four")],
  [3 · Prime fields], [#raw("Wild.permuted")],
  [4 · Two-sided bound], [#raw("SS3.LinearModel.twoSided")],
  [5 · Direct sums], [#raw("SS3.represented_blocks")],
  [6 · Count vectors], [#raw("SS3.colourTrimMinor_count_vectors")],
  [7 · General matroids], [#raw("SS3.twoSided_of_small") #linebreak() #raw("SS3.twoSided_gap")],
  [8 · Quotient tests], [#raw("SS3.LinearModel.small_iff") #linebreak() #raw("SS3.small_support")],
  [9–10 · Minimum cost], [#raw("SS3.LinearModel.optimum") #linebreak() #raw("SS3.LinearModel.optimum_avoid")],
  [§7.2 · Trees], [#raw("SS3.exists_minCostSpanningTree_with_sum")],
  [11 · Robustness], [#raw("SS3.LinearModel.robust_of_coatom_deletion_full_rank")],
  [12 · Cuts], [#raw("SS3.CutMargin.count") #linebreak() #raw("SS3.CutMargin.pack")],
  [13 · Rank profiles], [#raw("SS3.dimensionProfile_bound")],
  [14 · Pencils], [#raw("SS3.pencil_support_eq_profileImage") #linebreak() #raw("SS3.pencil_profileBound")],
  [15 · Geometry], [#raw("SS3.minkowski_bound") #linebreak() #raw("SS3.projectionProfile_bound")],
  [16 · Polynomials], [#raw("SS3.polynomialTwoSided_gap") #linebreak() #raw("SS3.polynomialTwoSided_of_small")],
)
]

The formal proof of Theorem 1 starts from an arbitrary finite matrix. Its proof uses the trivial-stabilizer case #raw("Wild.detBound") over an infinite degree-zero field. Theorem 2 combines that estimate with descent for finite base fields and a change of base to the stabilizer field. The separate results of #refno(3) needed for general matroids are proved within the distribution. The low-rank layer argument uses #raw("SS3.costBlocks_low_layers").

The project contains 206 Lean files with 19,059 physical lines, including two verification programs. Kernel replay covered all 2,244 declaration records in 204 proof modules, including 1,890 theorem records. The axiom audit found only propositional extensionality, classical choice and quotient soundness. The module #raw("Example.lean") verifies the sharp example over $FF_4$ in Section 1.3, including the determinant space and its stabilizer field.

For Corollary 8 Lean proves the membership equivalence and size bound. The enumeration cost is a separate argument. The code interpretation uses column ranks and minors. The proofs for graphs and pencils include incidence ranks and the Cauchy–Binet expansion respectively. The geometric interpretations in Section 9.3 and Lorentzian support criterion use #refno(6) and #refno(7). The formal statements take the corresponding rank profiles or exchange condition as input.

#pagebreak()
#refs[
[1] A. Schrijver and P. D. Seymour. #link("https://ir.cwi.nl/pub/1609/1609D.pdf")[Spanning trees of different weights]. _DIMACS Series in Discrete Mathematics and Theoretical Computer Science_ *1* (1990), 281–288.

[2] M. DeVos, L. Goddyn and B. Mohar. #link("https://doi.org/10.1016/j.aim.2008.11.003")[A generalization of Kneser’s addition theorem]. _Advances in Mathematics_ *220* (2009), no. 5, 1531–1548. The numbers refer to the #link("https://www.sfu.ca/~mohar/Reprints/2009/BM09_AM220_DeVos_KneserAdditionTh.pdf#page=8")[authors’ manuscript], PDF pp. 8–9. Conjecture 1.13 is Conjecture 2.5 in the #link("https://www.sfu.ca/~mdevos/papers/capital.pdf#page=6")[earlier version].

[3] C. Ding. The Schrijver–Seymour inequality in rank three and bounds in arbitrary rank. Zenodo preprint (2026), Theorems A and C. DOI #link("https://doi.org/10.5281/zenodo.25658913")[10.5281/zenodo.25658913].

[4] S. Liu, T. Oki and C. Xu. #link("https://arxiv.org/abs/2610.32798")[Proximity theorem and FPT algorithm for minimum group-labeled matroid bases]. arXiv:2610.32798 (2026).

[5] R. Rado. #link("https://doi.org/10.1093/qmath/os-13.1.83")[A theorem on independence relations]. _Quarterly Journal of Mathematics_ *13* (1942), 83–89.

[6] F. Castillo, Y. Cid-Ruiz, B. Li, J. Montaño and N. Zhang. #link("https://doi.org/10.1016/j.aim.2020.107382")[When are multidegrees positive?] _Advances in Mathematics_ *374* (2020), article 107382. #link("https://arxiv.org/abs/2005.07808")[Theorems A, C and 6.9].

[7] P. Brändén and J. Huh. #link("https://doi.org/10.4007/annals.2020.192.3.4")[Lorentzian polynomials]. _Annals of Mathematics_ (2) *192* (2020), no. 3, 821–891. #link("https://annals.math.princeton.edu/wp-content/uploads/annals-v192-n3-p04-s.pdf#page=25")[Theorem 2.25].

[8] C. Bachoc, O. Serra and G. Zémor. #link("https://doi.org/10.1007/s00493-016-3529-0")[Revisiting Kneser’s theorem for field extensions]. _Combinatorica_ *38* (2018), no. 4, 759–777.

[9] X.-D. Hou, K. H. Leung and Q. Xiang. #link("https://doi.org/10.1006/jnth.2002.2793")[A generalization of an addition theorem of Kneser]. _Journal of Number Theory_ *97* (2002), 1–9.
]
#v(6pt)
#text(9.6pt,fill:accent)[*Earlier versions.* The #link("https://doi.org/10.5281/zenodo.25656108")[first edition] treated characteristic zero and the tame case. #link("https://doi.org/10.5281/zenodo.25661254")[Version 2] added the two-sided bound. The archived #link("https://doi.org/10.5281/zenodo.25866615")[version 3] removed the characteristic restriction. Version 4 presents the two main results together, adds a sharp example with a Lean proof and states the projection bound over arbitrary fields. Theorems and corollaries now have consecutive numbers.]

#text(9.6pt,fill:accent)[*Disclosure.* AI assistants contributed to the mathematical development, drafting, revision and Lean formalization. The manuscript has not undergone external peer review.]
