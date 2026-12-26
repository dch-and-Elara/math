#import "style.typ": *
#show: paper.with("10.5281/zenodo.25656108", "Basis weights of representable matroids", "The Schrijver–Seymour inequality for representable matroids", [
We prove the stabilizer form of the Schrijver–Seymour basis-weight conjecture for matroids representable in characteristic zero, allowing finite lists of weights in any abelian group. In characteristic $p>0$ the proof applies when the effective label differences modulo the stabilizer generate a group without $p$-torsion. The main step is a dimension bound for determinants over a product of fields. Perturbing one column at a time links the kernel of a maximal-rank determinant map to the multiplicative stabilizer of its image.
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

We first prove the linear algebra estimate. We then encode single weights by units of a group algebra. The last section removes finiteness, aperiodicity and the single-weight restriction.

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
Fix $i$ and $w in V$. Replace $u_i$ by $u_i+t w$. The resulting last-column map is $L+t B$, where $B$ uses $w$ in position $i$. The two requirements persist for all but finitely many $t$, as one can take their witnessing polynomials nonzero at zero. Maximality now gives the hypothesis of @pencil. Alternation and @expansion imply
$ -a_i L(w)=B z in U. $
As $w$ was arbitrary, $a_i$ stabilizes $U$ and hence is scalar. Thus $ker L$ is exactly the $K$-span of the first $r-1$ columns. Rank–nullity gives
$ dim_K D >= dim_K U=dim_K V-r+1. $
#qed


= Single weights in a finite group

Suppose $B$ is a finite abelian group whose order is invertible in the representing field. Let $N$ have rank $r>0$, single labels $w(e) in B$ and basis-sum set $T$ with trivial stabilizer. Extend the representing field to an algebraic closure $K$. This preserves all ranks, as can be seen from the minors of a representing matrix. Choose representing columns $v_e in K^r$ spanning $K^r$.

In the group algebra $A=K[B]$, denote the basis symbol at $g$ by $[g]$. Thus $[g][h]=[g+h]$. Decompose $B$ into cyclic factors. For every factor of order $n$, the polynomial $X^n-1$ splits into distinct linear factors over $K$, since $n$ is invertible. The Chinese remainder theorem and the tensor product decomposition of the group algebra give $A ≅ K^(|B|)$. Each $[g]$ is a unit and has nonzero value in every product coordinate.

Write $V_g="span"_K {v_e : w(e)=g}$ and set
$ V=⨁_(g in B) [g] V_g subset.eq A^r. $
Independence of the group symbols gives the direct sum. Each coordinate projection maps $V$ onto $K^r$, because it multiplies each contributing column by a nonzero scalar. Moreover,
$ dim_K V = sum_(g in B) r_N (w^(-1) (g)), quad D(V)="span"_K {[t] : t in T}. $ <ident>
Indeed, a determinant of generating columns is the ordinary determinant times the symbol indexed by the sum of their weights. Its scalar coefficient is nonzero exactly when those columns form a basis. Every member of $T$ occurs in this way.

If $a=sum_g c_g [g]$ stabilizes $D(V)$, then $a[t] in D(V)$ for each $t in T$. The symbols $[g+t]$ are distinct as $g$ varies. Hence $c_g != 0$ implies $g+T subset.eq T$. Finiteness gives equality, and aperiodicity gives $g=0$. The stabilizer is scalar. Applying Lemma 2 to @ident proves
$ |T| >= 1-r+sum_(g in B) r_N (w^(-1) (g)). $ <finite>

= From arbitrary lists to the finite case

#proof #emph[of Theorem 1.] For $r=0$ the only basis is empty, $S={0}$, and the inequality is an equality. Assume $r>0$ and discard loops. They contribute no rank to any $E_Q$.

*Quotient and translate.* Put $S_0=pi(S)$. It has trivial stabilizer because $S$ is a union of whole $H$-cosets and $H$ is its full stabilizer. Choose $lambda_0 in Lambda$. Subtract $lambda_0$ from every projected label. All new labels belong to $Gamma$ and the resulting basis sums form $T=S_0-r lambda_0$, still aperiodic. In particular $|S|=|H| |T|$.

*Replace lists by parallel columns.* For each element make one copy of its representing column for every distinct translated label in its list. Denote the resulting matroid by $N$ and the single label map by $w$. A basis uses at most one copy of any element and projects to an original basis. Conversely, every admissible choice on an original basis lifts. The set of sums is therefore exactly $T$, and the fibre of $g$ has rank $r_M (E_(g+lambda_0))$.

*Keep periods under control.* Write the finitely generated group $Gamma$ as $A_0 ⊕ ZZ^b$, with $A_0$ finite. In characteristic $p>0$ the assumed absence of $p$-torsion implies $p$ does not divide $|A_0|$. Choose a positive integer $L$ larger than every absolute difference of free coordinates between members of
$ J=w(E(N)) union T union (T+(T-T)), $
taking $L$ prime to $p$ in positive characteristic. Reduction on the free coordinates gives a homomorphism
$ rho: Gamma arrow.r B=A_0 ⊕ (ZZ\/L ZZ)^b $
injective on $J$. The order of $B$ is invertible in the field.

To see why the third set in $J$ is needed, let $h$ stabilize $rho(T)$. Fix $t_0 in T$ and write $h=rho(t)-rho(t_0)$ for some $t in T$. For every $s in T$ the image of $s+t-t_0$ lies in $rho(T)$. Injectivity on $J$ implies $s+t-t_0 in T$. Thus $t-t_0$ stabilizes $T$, forcing $t=t_0$ and $h=0$. Injectivity on labels preserves the fibre ranks. Applying @finite to $rho compose w$ and multiplying by $|H|$ proves @bound. #qed

The order condition is used only to split the finite group algebra. If a cyclic factor has order $p$ in characteristic $p$, the element $[g]-[0]$ for a generator of that factor is a nonzero nilpotent. The product-of-fields argument then ceases to apply. The inequality for those labels and the general abstract matroid problem remain outside the present theorem.

#refs[
[1] A. Schrijver and P. D. Seymour. #link("https://ir.cwi.nl/pub/1609/1609D.pdf")[Spanning trees of different weights]. _DIMACS Series in Discrete Mathematics and Theoretical Computer Science_ *1* (1990), 281–288.

[2] M. DeVos, L. Goddyn and B. Mohar. #link("https://doi.org/10.1016/j.aim.2008.11.003")[A generalization of Kneser’s addition theorem]. _Advances in Mathematics_ *220* (2009), 1531–1548. Conjecture 1.13, numbered 2.5 in the #link("https://www.sfu.ca/~mdevos/papers/capital.pdf")[preprint].
]
