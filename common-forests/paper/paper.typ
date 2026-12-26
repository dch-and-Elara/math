#import "style.typ": *
#show: paper.with("10.5281/zenodo.25656139", "Common forests under edge permutations", "Common forest covers under two labellings of a simple graph", [
For every integer $k>=2$ we construct a simple 2-connected graph with two edge labellings such that each labelling admits a partition into $k$ forests, whereas a common partition needs $k+1$ colours and the common fractional covering number is strictly less than $k$. The difference between the two common covering numbers tends to $11/9$ along a choice of parameters. This disproves the fractional strengthening of the Aharoni–Berger bound even for isomorphic graphic matroids. The construction splits the common vertex of many copies of a four-vertex obstruction. A uniform list of common spanning trees gives the exact fractional optimum.
])

= Common covers

Let two graphs $G,H$ carry the same finite set $E$ of edge labels, each used exactly once in each graph. A set of labels is a _common forest_ if it is acyclic in both graphs. Let $chi(G,H)$ be the minimum number of common forests covering $E$. Removing repeated labels gives a partition with at most as many parts. The fractional parameter is
$ chi^ast (G,H)=min {sum_(F in cal(F)) x_F : x_F >= 0, quad sum_(F ∋ e) x_F >= 1 " for every " e in E}, $
where $cal(F)$ consists of the common forests. Write $chi(G)$ for the one-graph parameter.

Aharoni et al. [1, Conjectures 1.10 and 1.16] distinguish two bounds for intersections of matroids. In the graphic case the first asks whether $chi(G,H)<=max(chi(G),chi(H))+1$. The stronger one replaces the maximum by $chi^ast (G,H)$. Our graphs attain equality in the first bound and violate the second.

#th[Theorem 1][
For integers $k>=2$ and $t>(3k(k-1))/2$ there is a simple 2-vertex-connected graph $D$ with $6 k t+4$ edges and two labellings $D_1,D_2$ satisfying
$ chi(D)=k, quad chi(D_1,D_2)=k+1, quad
chi^ast (D_1,D_2)=alpha := (3 k t)/(3t+k-1). $ <main>
]

Taking $t=(3k(k-1))/2+1$, the difference in @main is
$ 1+(k(k-1))/(3t+k-1) arrow.r 11/9 quad (k arrow.r infinity). $
For example, $k=2$ and $t=4$ give a 52-edge graph with common parameters $3$ and $24/13$. The parameter $t$ is a sufficient replication count. We do not assert minimality.

We first construct a pair on just $3 k t$ labels. Its members have $3t+k$ vertices each, and one is the complete bipartite graph $K_(k,3t)$. Section 5 converts this pair into two labellings of one graph.

= A block and its split graphs

The four-vertex obstruction in [1, Example 1.9] pairs the edges of $K_4$ by opposite edges. We use the following multiplicities, with every occurrence carrying a different label.

#align(center)[
#table(columns: 3,align: center,inset:(x:10pt,y:4pt),stroke:none,
table.hline(stroke:.7pt+ink),
[*Opposite pair*],[*One occurrence*],[*$k-1$ occurrences*],
table.hline(stroke:.35pt+ink),
[$J_1$],[$12$],[$34$],
[$J_2$],[$13$],[$24$],
[$J_3$],[$23$],[$14$],
table.hline(stroke:.7pt+ink))
]

In particular $w_(i j)=h_i+h_j$ for the multiplicity of type $i j$, where
$ h_1=h_2=h_3=1/2, quad h_4=k-3/2, quad sum_i h_i=k. $
Each pair has $k$ labels. Use $t$ disjoint copies of this label set. In each of the two graphs introduce $k$ global vertices called roots, $R_1,...,R_k$.

*The triangle graph $G$.* In each block put a private triangle on $v_1,v_2,v_3$ with its three singleton labels. Attach the $k-1$ labels of type $i 4$ to edges joining $v_i$ to all roots except $R_(lambda_i)$, where $(lambda_1,lambda_2,lambda_3)=(1,2,1)$. Use the increasing order of available roots to assign copy indices.

*The bipartite graph $H$.* In each block put one private vertex $b_J$ for each opposite pair. Match the $k$ labels in $J$ bijectively to the $k$ edges from $b_J$ to the roots, starting with the triangle edge at the first root and then taking the spokes in copy order. This gives $H=K_(k,3t)$.

Both graphs are simple. In $G$ every block joins all roots, since each root meets at least one triangle vertex. Deleting a root leaves every triangle attached to all surviving roots. Deleting a private vertex leaves two adjacent triangle vertices with root neighbours, and another intact block connects all roots. Thus $G$ is 2-connected. Both parts of $H$ have size at least two, giving the same conclusion.

== The cost of identifying the roots

Identify all roots of each graph to one vertex, keeping the labels. In the first identified graph the blocks are copies of the multigraph on four vertices above, sharing only vertex 4. In the second, every block consists of three parallel classes attached to the common vertex. Every circuit is contained in one block, so ranks and nullities add over blocks.

For a set $X$ let $r(X)$ denote its graphic rank in a split graph and $r_0 (X)$ its rank after identification. Use spanning subgraphs, including isolated vertices. If $p(X)$ components contain roots before identification, then $k-1$ vertices disappear and the component count falls by $p(X)-1$. Hence
$ r(X)-r_0 (X)=k-p(X) in [0,k-1]. $ <split>
In particular, a forest remains a forest on splitting the roots. Conversely, a forest in the split graph acquires nullity at most $k-1$ on identification.

= The integral obstruction

#th[Lemma 2][In one identified block, every three-label common forest is a star. The block admits a partition into $k+1$ common forests, but no partition into $k$ common stars.]

#proof A three-edge forest in the first graph uses distinct types and is a spanning tree on four vertices. A path uses its two end edges from the same opposite pair, forbidden in the second graph. A star meets each pair once.

If $k$ stars partitioned the block and $x_i$ stars had centre $i$, we would have $x_i+x_j=w_(i j)$ for every type. In particular
$ 2 x_1=w_(12)+w_(13)-w_(23)=1, $
which is impossible. For the upper bound, give vertices $1,2,3$ one star each and vertex $4$ exactly $k-2$ stars. There are $k+1$ stars available. Assign each type to distinct available stars centred at its endpoints. The number of such stars is at least its multiplicity, and choices for different types never compete. Discard unused positions in the stars. #qed

#th[Proposition 3][The split pair satisfies $chi(G,H)=k+1$.]

#proof Use the same $k+1$ colour names in every block of Lemma 2. The union in each colour is a forest in both identified graphs and therefore in both split graphs by @split.

Suppose instead that $k$ common colours suffice. In each identified graph the total nullity, summed over the $k$ colours, is at most $k(k-1)$ by @split. Call a block defective if some colour has positive nullity in the first identified graph on that block. At most $k(k-1)$ blocks are defective.

In every remaining block all colour classes are forests on four vertices. There are $3k$ labels in the block, so each class has three edges and is a spanning tree. They cannot all be stars. Nor can exactly one be a path. The other $k-1$ stars would leave exactly one label in every opposite pair, whereas a path uses two labels from one pair. Thus at least two colours are paths. Each contributes at least one unit of nullity in the second identified graph. If $a$ blocks are defective, this gives
$ a<=k(k-1), quad 2(t-a)<=k(k-1). $
Addition after doubling the first bound gives $2t<=3k(k-1)$, a contradiction. #qed

= An explicit optimal fractional cover

We construct a list of common forests with uniform multiplicities. Write $n=3t+k-1$. For a triangle vertex $i in {1,2,3}$ call the opposite triangle edge and all spokes at $i$ _group_ $i$. Number the copies $0,...,k-1$, with zero for the triangle edge. Thus group $i$ is $J_(4-i)$. In $H$ copy $j$ of group $i$ goes to root $R_(j+1)$.

== One exceptional block

Set $m(1)=2$, $m(2)=1$, $m(3)=2$. A special choice of type $a in {1,2,3}$ takes the entire group $a$, copy 1 of group $m(a)$, and copy 0 of the remaining group.

In $H$ this is a spanning tree on the roots and the three private vertices. The vertex of group $a$ meets every root and the other two vertices are leaves. In $G$ the two triangle edges connect the three private vertices. The spokes at $a$ meet every root except $R_(lambda_a)$, while the first spoke at $m(a)$ meets exactly this missing root. We again obtain a tree.

An ordinary choice is any star of the identified four-vertex graph, with one occurrence for each incident type. It uses exactly one label of each group. After splitting, each component of the chosen edges in a block, counting isolated vertices, meets exactly one root in either graph. Indeed the identified subgraph is a tree, so a path between distinct roots before identification would create a cycle. Each private vertex has a path to a root by lifting the path to the identified vertex. Consequently one special block together with ordinary choices in every other block is a common spanning tree.

== Balancing the occurrences

Index $6 k t$ rounds by a block $b$, a type $a$, and a repetition index from 1 to $2k$. Use the special choice of type $a$ in block $b$. For each fixed block there remain $N=6k(t-1)$ ordinary rounds. We specify its choices independently of the other blocks.

Let $h_(i j)$ count the special types using copy $j$ of group $i$. The required number of ordinary occurrences is
$ d_(i j)=2(n-k h_(i j)). $ <demand>
Every entry is nonnegative since $h_(i j)<=3$ and $t>=2k$ by hypothesis. Each group contributes all $k$ labels in one special type and one label in each of the other two. Thus
$ sum_(j=0)^(k-1) d_(i j)=2(k n-k(k+2))=N. $
The triangle edges have special counts $(h_(1 0),h_(2 0),h_(3 0))=(2,1,3)$. Write $q_i=d_(i 0)$. The three even integers $q_i$ satisfy the triangle inequalities, since the strongest one reduces to $n>=4k$. Also
$ (q_1+q_2+q_3)/2=3n-6k<=N, $
using $t>=2k$ and $k>=2$.

Choose the centre of the ordinary star to be $i$ in $(q_j+q_l-q_i)/2$ rounds for each permutation $(i,j,l)$ of the triangle vertices, counting each centre once. Use vertex 4 in all remaining rounds. The triangle edge opposite $i$ then appears exactly $q_i$ times. In the other $N-q_i$ rounds the star requires a spoke of group $i$. Assign its indices in any order with multiplicities $d_(i j)$ for $j>0$. These assignments are independent across groups.

#th[Proposition 4][There is a list of $6 k t$ common spanning trees of the split pair in which every label occurs exactly $2n$ times. In particular $chi^ast (G,H)=alpha$.]

#proof The ordinary occurrences in @demand and the $2k h_(i j)$ special occurrences sum to $2n$ for every label. Weighting each tree by $1/(2n)$ gives total weight $(3 k t)/n$. Conversely every common forest has at most $n$ edges. Summing the covering constraints over the $3 k t$ labels proves the lower bound. #qed

#th[Proposition 5][Each of $G$ and $H$ has covering number $k$.]

#proof In $H$ colour by copy index. In $G$ first restrict to copies 0 and 1 in every group. In the identified block, colour the triangle edges opposite vertices 1 and 3 and the spoke at 1 red. Colour the remaining three edges blue. Both classes are spanning trees. For each further copy index use a separate colour on its three spokes. The colours extend over all blocks and survive splitting by @split. Finally, $(3 k t)/n>k-1$ since $3t>(k-1)^2$, so the vertex count requires at least $k$ forests for either graph. #qed


= Two labellings of a single graph

#th[Lemma 6][Let $G,H$ be simple 2-connected graphs on a common label set, with integral and fractional common covering numbers $c$ and $beta>1$. If $L>=1$ is an integer with $(2L)/(2L-1)<=beta$, there are two labellings of one simple 2-connected graph on $2|E|+2L$ edges with the same two common covering numbers.]

#proof Place disjoint copies of $G,H$ on the left and right, respectively, and reverse the placement in the second graph. Use a separate copy of the label set on each side. In each graph type fix two distinct terminals. Join corresponding terminals across the two sides by two disjoint paths with fresh interior vertices and the same fresh labels in both graphs. Take lengths $1$ and $2L-1$, or two paths of length $2$ for the application at $L=2$. Exchanging the sides and reversing both paths gives an unlabelled isomorphism.

Deletion of a vertex breaks at most one path, leaves both old sides connected and leaves any path fragments attached to a side. Thus the new graph is simple and 2-connected. Every simple cycle using a new edge traverses both entire paths. Consequently two forests on the old sides remain a forest upon adding any proper subset of the new labels.

Restriction to the left side gives both lower bounds. Use a common $c$-colour partition on each side and put the new edges in at least two colours, possible since $c>=2$. For the fractional upper bound normalize an optimal cover to a probability distribution. Draw common forests on the two sides and omit one uniformly random new edge, retaining all other new edges. Every old label is included with probability at least $1/beta$, and every new label with probability $1-1/(2L)>=1/beta$. Scaling by $beta$ proves the claim. #qed

#proof #emph[of Theorem 1.] Use Propositions 3–5 and apply Lemma 6 with $L=2$, since $alpha>k-1/3>=5/3$. The underlying graph itself has a $k$-forest partition by using the individual partitions on the two sides and distributing the new edges over two colours. Restriction to either side shows that $k$ are necessary. #qed

#refs[
[1] R. Aharoni, E. Berger, A. Joó, D. Kotlar and R. Ziv. #link("https://arxiv.org/abs/2612.35205")[The chromatic number of the intersection of matroids]. arXiv:2612.35205 (2026).
]
