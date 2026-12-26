#import "style.typ": *
#show: paper.with("10.5281/zenodo.25661254", "Basis weights of representable matroids", "The Schrijver–Seymour inequality for representable matroids", [
For each coset of the stabilizer of a basis-sum set, count the largest and smallest number of labels that a basis can take in that coset. We prove two lower bounds from these counts and take the stronger one separately on each direct summand. This gives a list-weighted extension of the Schrijver–Seymour inequality over arbitrary abelian groups for matroids representable in characteristic zero. In positive characteristic the torsion test can be made within summands. Applications include prescribed sums at minimum cost, counts of spanning trees with a given sum, and group gradings of positive semidefinite determinants and homogeneous polynomials.
])

= Basis sums and periods

Let $M$ be a finite matroid on $E$, with rank function $r_M$ and rank $r$. Assign to each element $e$ a nonempty finite set $W(e)$ in an additive abelian group $G$. Each basis contributes all sums obtained by choosing a weight independently from each of its elements. Write
$ S = union.big_(B " basis of " M) { sum_(e in B) w_e : w_e in W(e) }, quad
H = { h in G : S+h=S }. $
For a coset $Q in G\/H$, put $E_Q = {e in E : W(e) inter Q != emptyset}$. An element may appear in several such sets. The group $H$ is finite, since translation of a fixed member of $S$ embeds $H$ into $S$.

#th[Theorem 1][
Suppose $M$ is representable over a field of characteristic zero. Then
$ |S| >= |H| (1-r+sum_(Q in G\/H) r_M (E_Q)). $ <bound>
The same conclusion holds for a representation in characteristic $p>0$ under the following hypothesis. Let $Lambda$ consist of the images in $G\/H$ of the weights on nonloops. The subgroup $Gamma = ⟨ Lambda-Lambda ⟩$ contains no nonzero element killed by $p$.
]

For single weights and trivial stabilizer, the right side of @bound is the sum of the ranks of the weight classes less $r-1$. Schrijver and Seymour [1, Conjecture 4.2] proposed this inequality and established the prime cyclic case [1, Theorem 2.1]. DeVos, Goddyn and Mohar [2] formulated the stabilizer bound and studied multiple weights. Our hypothesis concerns the representation of $M$ and leaves the weight group unrestricted in characteristic zero. This applies, in particular, to all graphic and regular matroids.

The role of the stabilizer can already be seen on a free matroid. Each element lies in its unique basis, and $r_M (E_Q)$ counts how many lists meet $Q$. With $pi:G arrow.r G\/H$ the quotient map, @bound becomes
$ |S| >= |H| (sum_(e in E) |pi(W(e))| - r + 1), $
the usual iterated sumset bound. The rank in @bound measures what remains of this count when different elements can substitute for one another in a basis.

We first prove the linear algebra estimate. We then encode single weights by units of a group algebra. Section 4 removes finiteness of the group, aperiodicity and the single-weight restriction. Sections 5–6 give the two-sided bound and a reduction by minors. On an $n$-cycle the lower bound grows from three to the exact value $n$. Sections 7–10 apply these results to optimization, graphs and polynomial supports.

= A dimension bound for determinants

Let $K$ be a field, $m>=1$, and $A=K^m$ with componentwise multiplication. Write $bold(1)$ for its identity. For a $K$-subspace $D subset.eq A$, let
$ cal(S)(D) = {a in A : a D subset.eq D}. $
This is a unital $K$-subalgebra. Given $V subset.eq A^r$, a $K$-linear subspace, define $D(V)$ as the $K$-span of the determinants of all $r$-tuples of columns in $V$. Determinants are taken over $A$, equivalently one coordinate at a time.

#th[Lemma 2][
Let $r>=1$. Suppose each coordinate map $V arrow.r K^r$ is onto and $cal(S)(D(V))=K bold(1)$. Then
$ dim_K D(V) >= dim_K V-r+1. $ <detbound>
]

#proof Write $D=D(V)$. For $r=1$ the claim follows from $D=V$. We may assume $K$ infinite, passing to its algebraic closure if necessary. Scalar extension preserves the two dimensions and commutes with taking the determinant space by multilinearity. Surjectivity is preserved. To see that the stabilizer remains scalar, suppose it has a member with two distinct coordinate values. Interpolation on the finite set of values produces a nonconstant zero–one vector in the same unital algebra, by selecting a level set. Such a vector already lies in $K^m$. If it preserves the extended space, it preserves $D$, since the intersection of the extension of $D$ with $K^m$ is $D$. This contradicts the hypothesis.

== Choosing the first columns

For $u=(u_1,...,u_(r-1)) in V^(r-1)$ define the last-column map and its image by
$ L_u (z)=det(u_1,...,u_(r-1),z), quad U_u=L_u (V) subset.eq D. $
We choose the first columns subject to two requirements.

+ At every coordinate, the projected columns are linearly independent.
+ For each nonconstant zero–one vector $e in A$ there is $z in V$ with $e L_u (z) in.not D$.

Both hold simultaneously on a nonempty open subset in the Zariski topology. For a given coordinate, surjectivity lets us make some minor nonzero. For a given $e$, if the second requirement were impossible then $e$ would carry every generating determinant into $D$, contradicting $cal(S)(D)=K bold(1)$. Fix a witnessing tuple and a linear functional vanishing on $D$ but nonzero on its product with $e$. Keeping the last column fixed gives a nonzero polynomial in the first columns. There are only finitely many coordinates and vectors $e$. The product of the witnessing polynomials is nonzero and the field is infinite.

Among tuples meeting both requirements take one maximizing $dim_K U_u$. Abbreviate $L=L_u$ and $U=U_u$. We have $cal(S)(U)=K bold(1)$, since a nonscalar member would again give a nonconstant zero–one vector preserving $U$, contrary to the second requirement.

== Perturbing a single column

We use the following elementary fact about a pencil of linear maps. If $"rank"(L+t B)<="rank" L$ for all but finitely many $t in K$, then
$ B(ker L) subset.eq "im" L. $ <pencil>
Indeed let $L x_1,...,L x_s$ be a basis of the image. If $z in ker L$ and $B z$ lies outside the image, the vectors $(L+t B)x_1,...,(L+t B)x_s,B z$ are independent at zero. A nonvanishing minor makes them independent for all but finitely many $t$. When $t!=0$ the last vector is $(L+t B)(z/t)$, a contradiction.

For $z in ker L$, independence at each coordinate gives a unique expansion
$ z=sum_(i=1)^(r-1) a_i u_i, quad a_i in A. $ <expansion>
#pagebreak()
Fix $i$ and $w in V$. Replace $u_i$ by $u_i+t w$. The resulting last-column map is $L+t B$, where $B$ uses $w$ in position $i$. The two requirements persist for all but finitely many $t$, as one can take their witnessing polynomials nonzero at zero. Maximality now gives the hypothesis of @pencil. Alternation and @expansion imply
$ -a_i L(w)=B z in U. $
As $w$ was arbitrary, $a_i$ stabilizes $U$ and hence is scalar. Thus $ker L$ is exactly the $K$-span of the first $r-1$ columns. Rank–nullity gives
$ dim_K D >= dim_K U=dim_K V-r+1. quad square.stroked $


= Single weights in a finite group

Suppose $B$ is a finite abelian group whose order is invertible in the representing field. Let $N$ have rank $r>0$, single labels $w(e) in B$ and basis-sum set $T$ with trivial stabilizer. Extend the representing field to an algebraic closure $K$. This preserves all ranks, as can be seen from the minors of a representing matrix. Choose representing columns $v_e in K^r$ spanning $K^r$.

In the group algebra $A=K[B]$, denote the basis symbol at $g$ by $[g]$. Thus $[g][h]=[g+h]$. Decompose $B$ into cyclic factors. For every factor of order $n$, the polynomial $X^n-1$ splits into distinct linear factors over $K$, since $n$ is invertible. The Chinese remainder theorem and the tensor product decomposition of the group algebra give $A ≅ K^(|B|)$. Each $[g]$ is a unit and has nonzero value in every product coordinate.

Write $V_g="span"_K {v_e : w(e)=g}$ and set
$ V=⨁_(g in B) [g] V_g subset.eq A^r. $
Independence of the group symbols gives the direct sum. Each coordinate projection maps $V$ onto $K^r$, because it multiplies each contributing column by a nonzero scalar. In particular each projection sees the full rank, even when several columns have the same weight.

#tag[Why the determinant sees exactly the basis sums.] Pick $e_1,...,e_r$ from the ground set. Multilinearity gives
$ det([w(e_1)]v_(e_1),...,[w(e_r)]v_(e_r)) = [sum_(j=1)^r w(e_j)] det(v_(e_1),...,v_(e_r)). $
The ordinary determinant vanishes unless these indices form a basis. If the indices do form a basis, division by this determinant recovers the group symbol itself. Since the weighted columns span $V$ over $K$, their determinants span $D(V)$. Consequently,
$ dim_K V = sum_(g in B) r_N (w^(-1) (g)), quad D(V)="span"_K {[t] : t in T}. $ <ident>

#tag[The scalar stabilizer.]

If $a=sum_g c_g [g]$ stabilizes $D(V)$, then $a[t] in D(V)$ for each $t in T$. The symbols $[g+t]$ are distinct as $g$ varies. Hence $c_g != 0$ implies $g+T subset.eq T$. Finiteness gives equality, and aperiodicity gives $g=0$. The stabilizer is scalar. Applying Lemma 2 to @ident proves
$ |T| >= 1-r+sum_(g in B) r_N (w^(-1) (g)). $ <finite>

#pagebreak()
= From arbitrary lists to the finite case

#proof #emph[of Theorem 1.] For $r=0$ the only basis is empty, $S={0}$, and the inequality is an equality. Assume $r>0$ and discard loops. They contribute no rank to any $E_Q$.

*Quotient and translate.* Put $S_0=pi(S)$. It has trivial stabilizer because $S$ is a union of whole $H$‑cosets and $H$ is its full stabilizer. Choose $lambda_0 in Lambda$. Subtract $lambda_0$ from every projected label. All new labels belong to $Gamma$ and the resulting basis sums form $T=S_0-r lambda_0$, still aperiodic. In particular $|S|=|H| |T|$.

*Replace lists by parallel columns.* For each element make one copy of its representing column for every distinct translated label in its list. Denote the resulting matroid by $N$ and the single label map by $w$. A basis uses at most one copy of any element and projects to an original basis. Conversely, every admissible choice on an original basis lifts. The set of sums is therefore exactly $T$, and the fibre of $g$ has rank $r_M (E_(g+lambda_0))$.

*Keep periods under control.* Write the finitely generated group $Gamma$ as $A_0 ⊕ ZZ^b$, with $A_0$ finite. In characteristic $p>0$ the assumed absence of $p$-torsion implies $p$ does not divide $|A_0|$. Choose a positive integer $L$ larger than every absolute difference of free coordinates between members of
$ J=w(E(N)) union T union (T+(T-T)), $
taking $L$ prime to $p$ in positive characteristic. Reduction on the free coordinates gives a homomorphism
$ rho: Gamma arrow.r B=A_0 ⊕ (ZZ\/L ZZ)^b $
injective on $J$. The order of $B$ is invertible in the field.

To see why the third set in $J$ is needed, let $h$ stabilize $rho(T)$. Fix $t_0 in T$ and write $h=rho(t)-rho(t_0)$ for some $t in T$. For every $s in T$ the image of $s+t-t_0$ lies in $rho(T)$. Injectivity on $J$ implies $s+t-t_0 in T$. Thus $t-t_0$ stabilizes $T$, forcing $t=t_0$ and $h=0$. Injectivity on labels preserves the fibre ranks. Applying @finite to $rho compose w$ and multiplying by $|H|$ proves @bound. #qed

The order condition is used only to split the finite group algebra. If a cyclic factor has order $p$ in characteristic $p$, the element $[g]-[0]$ for a generator of that factor is a nonzero nilpotent. The product-of-fields argument then ceases to apply. We next show how to localize the order condition when the choices split into independent blocks.

= The two sides of a colour count

Let $K<=G$. Call the elements of $G\/K$ colours. For a colour $C$, let $u_C$ and $l_C$ be the largest and smallest number of times that $C$ occurs in a labelled basis. In addition to $E_C$, write $E_(overline(C))={e: W(e) without C != emptyset}$. These two sets may overlap. An independent set of maximum size in either one extends to a basis, so
$ u_C=r_M (E_C), quad l_C=r-r_M (E_(overline(C))). $ <extrema>
Define
$ U(K)=sum_C u_C-r, quad V(K)=r-sum_C l_C, quad D(K)=max{U(K),V(K)}. $ <profile>
Both excesses are nonnegative. The sum $U(K)+V(K)$ is the sum of the ranges $u_C-l_C$. Theorem 1 gives the contribution from $U(H)$.

#th[Theorem 3. Two-sided list bound][
If $M$ is representable in characteristic zero, then
$ |S| >= |H|(1+D(H)). $ <two>
The same holds in characteristic $p>0$ if the group generated by the differences of all projected labels on the ground set has no nonzero element killed by $p$.
]

#pagebreak()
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
Suppose each block is representable in characteristic zero, or over a field of characteristic $p_i>0$ for which the differences of labels within that block in $Q$ generate a group without $p_i$-torsion. The field may depend on the block. Then
$ |S| >= |H|(1+sum_i D_i (H)). $ <blocks>
For a circuit-connected block with single weights the difference group in this test equals $⟨ T_i-T_i ⟩$.
]

#proof Each $T_i$ is aperiodic, since a period of a summand is a period of the sum $T=sum_i T_i$. Apply Theorem 3 in $Q$ to each one. The aperiodic sumset inequality of Kneser gives $|T|>=1+sum_i (|T_i|-1)$, proving @blocks. The sumset inequality also follows by applying Theorem 1 to a free matroid with lists $T_i$.

Within a single-weight block, differences of basis sums are sums of label differences. Conversely, if two distinct elements lie in a common circuit, extend the circuit with one of them removed to a basis. Inserting the missing element and removing the other gives a second basis realizing their label difference. This proves the assertion when every pair is in a common circuit. #qed

For example, take two rank-one blocks over $FF_2$ with two parallel elements each, labelled $(0,0),(0,1)$ and $(1,0),(1,1)$ in $ZZ\/2 ⊕ ZZ\/5$. The total sumset is $\{1\} times \{0,1,2\}$ and is aperiodic. The difference $(1,0)$ prevents a global application of the positive-characteristic criterion. Both internal difference groups are contained in $\{0\} times ZZ\/5$. The bound in @blocks gives three, with equality.

#pagebreak()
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

= Prescribed sums at minimum cost

Give each element a cost $c(e)$ in a linearly ordered abelian group. Let $S_"opt"$ be the label sums obtained by the bases of globally minimum cost. For each distinct cost $t$ let $F_t$ and $F_(<t)$ be the sets of elements of cost at most $t$ and strictly below $t$. Put
$ M_t=(M|F_t) slash F_(<t), quad D_c (K)=sum_t D_(M_t) (K). $
The lists are inherited from the original elements. The ranks can be computed on the original matroid, since
$ r_(M_t) (A)=r_M (F_(<t) union (A inter F_t))-r_M (F_(<t)). $

#th[Theorem 7. The optimal face][
Write $H_o="stab"(S_"opt")$. If $M$ is representable in characteristic zero, then
$ |S_"opt"| >= |H_o| (1+D_c (H_o)). $ <opt>
The same holds if every layer has rank at most three. For single weights it suffices that each layer has rank or corank at most three. When $G$ is finite, every prescribed sum occurs at minimum cost if
$ 1+D_c (K)>=[G:K] quad "for every proper subgroup" K<G. $ <optall>
]

#pagebreak()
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

#pagebreak()
= How many bases realize a prescribed sum?

Assume that $G$ is finite and nontrivial. Write $m=|E|$ and let $N_s$ count distinct bases that admit a choice of labels summing to $s$. Different choices on the same basis count just once. Call a system $b$-robust if every target can still be reached by a basis of $M$ disjoint from any prescribed set of at most $b$ elements.

#th[Theorem 9. Multiplicity and packing][
Suppose $M$ is representable in characteristic zero, $r>=|G|-1$, and $b>=0$ is an integer. For each maximal proper subgroup of $G$ and each of its cosets $C$, suppose that $E_(overline(C))$ still has rank $r$ after deletion of any $b$ or fewer elements. Then the system is $b$-robust. In particular, for every $s in G$,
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

#pagebreak()
= Group gradings of rank profiles

Take $NN={0,1,...}$. Let $I$ be a finite index set, $V_i$ a family of subspaces in a finite-dimensional vector space over a field of characteristic zero, and $w_i in G$. Put $f(J)=dim sum_(i in J)V_i$ and $d=f(I)$. Consider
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

#pagebreak()
== Chords and projections

For nonempty sets $A_i$ in a finite-dimensional real space, let $f(J)$ be the affine dimension of their Minkowski sum over $J$. Allow the empty sum to be the origin. For a second construction, let $pi_i:U arrow.r U_i$ be linear maps over a characteristic-zero field, with all spaces finite-dimensional. Take $f(J)$ to be the rank of the joint map $pi_J=(pi_i)_(i in J)$.

#th[Corollary 13][
Both functions satisfy the conclusions of Theorem 11. In the first construction $cal(B)(f)$ consists exactly of the vectors $a$ of total size $d$ for which one can simultaneously choose $a_i$ chords $x-y$, $x,y in A_i$, to form a linearly independent family.
]

#proof The direction space of a Minkowski sum is the sum of the direction spaces. Subtracting two sums proves one inclusion. Fixing all entries but one proves the other. Choose a basis from the actual differences in each direction space and use the independent representative argument of Theorem 11. For projections use the subspaces $"im"(pi_i^*)$ in $U^*$. The sum of the selected subspaces equals the image of $pi_J^*$, which has rank $f(J)$. #qed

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

The source distribution uses Lean 4.37.1 with Mathlib at the matching release. The project imports the proofs of the rank-three and arbitrary-rank results used from #refno(3). The new arguments start with matroids, representing columns, edge endpoints, subspaces, matrices or polynomials as appropriate. The statement for minimum spanning trees includes the passage from edges to the incidence representation. The determinant statement includes Cauchy–Binet and factorization of the coefficient matrices.

#block(inset:(y:2pt))[
#set text(size:9.4pt)
#show raw: set text(size:8.7pt)
#table(columns:(1.15fr,2.12fr), inset:(x:6pt,y:3.5pt), stroke:none,
  fill: (_, row) => if row == 0 {ink} else if calc.odd(row) {rgb("#eff4f5")},
  table.header(text(white,weight:"semibold")[Result], text(white,weight:"semibold")[Selected Lean declarations in SS3]),
  [Two-sided bound], [#raw("LinearModel.twoSided") · #raw("matrix_twoSided")],
  [Positive characteristic], [#raw("LinearModel.twoSided_tame") · #raw("tame_blocks")],
  [Direct sums], [#raw("spread_sigma") · #raw("tame_connected_blocks")],
  [Reduction by minors], [#raw("colourTrimMinor_count_vectors")],
  [Arbitrary matroids], [#raw("twoSided_of_small") · #raw("twoSided_gap")],
  [Minimum cost], [#raw("LinearModel.optimum") · #raw("LinearModel.optimum_avoid")],
  [Spanning trees], [#raw("exists_minCostSpanningTree_with_sum")],
  [Counts and packing], [#raw("CutMargin.count") · #raw("CutMargin.pack")],
  [Linear rank profiles], [#raw("dimensionProfile_bound") · #raw("profile_full_of_coatoms")],
  [Determinants], [#raw("pencil_support_eq_profileImage") · #raw("pencil_profileBound")],
  [Geometry], [#raw("minkowski_bound") · #raw("projectionProfile_bound")],
  [Polynomial support], [#raw("polynomialTwoSided_gap") · #raw("polynomialTwoSided_of_small")],
)
]

The distribution contains 185 Lean files with 16,982 physical lines, including two verification programs. Of these, 54 files and 5,796 lines form the extension. The audit of the 183 proof modules found only propositional extensionality, classical choice and quotient soundness as axioms. Starting with the external libraries alone, the Lean kernel replayed all 1,936 project declarations, including 1,640 theorem declarations.

The geometric interpretations from #refno(6) and the identification of Lorentzian supports from #refno(7) are literature references. The formal results use the explicit chord, linear projection and exchange conditions stated above.

#refs[
[1] A. Schrijver and P. D. Seymour. #link("https://ir.cwi.nl/pub/1609/1609D.pdf")[Spanning trees of different weights]. _DIMACS Series in Discrete Mathematics and Theoretical Computer Science_ *1* (1990), 281–288.

[2] M. DeVos, L. Goddyn and B. Mohar. #link("https://doi.org/10.1016/j.aim.2008.11.003")[A generalization of Kneser’s addition theorem]. _Advances in Mathematics_ *220* (2009), 1531–1548. Conjecture 1.13, numbered 2.5 in the #link("https://www.sfu.ca/~mdevos/papers/capital.pdf")[preprint].

[3] C. Ding. #link("https://doi.org/10.5281/zenodo.25658913")[The Schrijver–Seymour inequality in rank three and bounds in arbitrary rank]. Preprint, 2026. Theorems A and C.

[4] S. Liu, T. Oki and C. Xu. #link("https://arxiv.org/abs/2610.32798")[Proximity theorem and FPT algorithm for minimum group-labeled matroid bases]. arXiv:2610.32798, 2026.

[5] R. Rado. #link("https://doi.org/10.1093/qmath/os-13.1.83")[A theorem on independence relations]. _Quarterly Journal of Mathematics_ *13* (1942), 83–89.

[6] F. Castillo, Y. Cid-Ruiz, B. Li, J. Montaño and N. Zhang. #link("https://arxiv.org/abs/2005.07808")[When are multidegrees positive?] arXiv:2005.07808. Theorems A, C and 6.9.

[7] P. Brändén and J. Huh. #link("https://arxiv.org/abs/1902.03719")[Lorentzian polynomials]. _Annals of Mathematics_ *192* (2020), 821–891. Theorem 2.25.
]
#v(3pt)
#text(9.2pt,fill:accent)[*Version history.* This version expands the #link("https://doi.org/10.5281/zenodo.25656108")[first edition] with Sections 5–10. The #link("https://github.com/dch-and-Elara/math/tree/main/basis-weights")[Lean project and theorem index] accompany this revision.]

#text(9.2pt,fill:accent)[*Disclosure.* AI assistants contributed to the mathematical development, drafting and Lean formalization. This expanded preprint has not undergone external peer review.]
