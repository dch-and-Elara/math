import Tower.WeilAnchorDivisors
import Tower.IsogenySeed

namespace Seven.Tower.Isogeny
open Seven.Tower.Dual Seven.Tower.Primes.Data
noncomputable section

/-- The column of the Weil pairing matrix for a branch point minus infinity.
Zero represents the value (+1) and one represents (-1). -/
def anchorSigns (i : PairIndex) : Signs :=
  fromSigns (fun j => if i = j then 0 else 1)

@[simp] theorem read_anchorSigns (i j : PairIndex) :
    readSign (anchorSigns i) j = if i = j then 0 else 1 :=
  read_from _ _

private theorem signs_ext {s t : Signs} (h : ∀ i, readSign s i = readSign t i) : s = t :=
  Prod.ext (Prod.ext (h (false,false)) (h (false,true)))
    (Prod.ext (h (true,false)) (h (true,true)))

private def anchorCombination {M : Type*} [AddCommMonoid M] (P : PairIndex → M)
    (s : Signs) : M :=
  s.1.1.val • P (false,false) + s.1.2.val • P (false,true) +
  s.2.1.val • P (true,false) + s.2.2.val • P (true,true)

private theorem map_anchorCombination {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (P : PairIndex → M) (s : Signs) :
    f (anchorCombination P s) = anchorCombination (fun i => f (P i)) s := by
  simp only [anchorCombination,map_add,map_nsmul]

/-- The branch matrix is (I+J) over `ZMod 2` and is its own inverse. -/
private theorem anchor_involution : ∀ s : Signs,
    anchorCombination anchorSigns (anchorCombination anchorSigns s) = s := by decide +kernel

variable {P : OddModel} {A : Type} [Field A] [Algebra ℚ A]

/-- Geometric branch coordinates fixed by the four actual classes. -/
def WeilChart.BranchAnchored (R : QuarticRoots P A)
    (W : WeilChart P.geometric R.label) : Prop :=
  ∀ i, W.bits (branchPoint R i) = anchorSigns i

private theorem anchored_combination (R : QuarticRoots P A)
    {W : WeilChart P.geometric R.label} (h : W.BranchAnchored R) (s : Signs) :
    W.bits (anchorCombination (branchPoint R) s) = anchorCombination anchorSigns s := by
  exact (map_anchorCombination W.bits.toAddMonoidHom _ s).trans
    (congrArg (fun f => anchorCombination f s) (funext h))

/-- The anchors determine the entire chart, including its action on every
geometric two-torsion class. -/
theorem WeilChart.BranchAnchored.unique {R : QuarticRoots P A}
    {W U : WeilChart P.geometric R.label}
    (hW : W.BranchAnchored R) (hU : U.BranchAnchored R) : W = U := by
  have hbits : W.bits = U.bits := by
    apply AddEquiv.ext
    intro x
    let s := anchorCombination anchorSigns (W.bits x)
    have hx : anchorCombination (branchPoint R) s = x :=
      W.bits.injective ((anchored_combination R hW s).trans (anchor_involution (W.bits x)))
    have h := (anchored_combination R hW s).trans (anchored_combination R hU s).symm
    simpa only [hx] using h
  cases W
  cases U
  cases hbits
  rfl

/-- Standard geometric Weil pairing on the Jacobian of a separable quintic.
The pairing is transported to the affine ideal class group using infinity as
base point. The geometric theorem supplies its size, Galois invariance, and
evaluation on pairs of Weierstrass points. -/
structure BranchWeilPairing (R : QuarticRoots P A) where
  pairing : GeomTwo P.geometric →+ GeomTwo P.geometric →+ Bit
  invariant : ∀ (g : Absolute) x y,
    pairing (actTwo P.geometric g x) (actTwo P.geometric g y) = pairing x y
  branchValues : ∀ i j, pairing (branchPoint R i) (branchPoint R j) =
    if i = j then 0 else 1
  twoCard : Nat.card (GeomTwo P.geometric) = 16

/-- The only external geometric input needed to produce the anchored charts. -/
def BranchWeilTheorem : Prop :=
  ∀ (P : OddModel) {A : Type} [Field A] [Algebra ℚ A] (R : QuarticRoots P A),
    Nonempty (BranchWeilPairing R)

namespace BranchWeilPairing
variable {R : QuarticRoots P A} (E : BranchWeilPairing R)

private def coordinate : GeomTwo P.geometric →+ Signs where
  toFun x := fromSigns (fun i => E.pairing x (branchPoint R i))
  map_zero' := by simp [fromSigns]
  map_add' x y := by
    apply signs_ext
    intro i
    rcases i with ⟨p,q⟩
    cases p <;> cases q <;> simp [fromSigns,readSign,map_add]

private theorem coordinate_anchor (i : PairIndex) :
    E.coordinate (branchPoint R i) = anchorSigns i :=
  congrArg fromSigns (funext (E.branchValues i))

private theorem coordinate_bijective : Function.Bijective E.coordinate := by
  have := Nat.finite_of_card_ne_zero (E.twoCard.trans_ne (by decide : 16 ≠ 0))
  apply Function.Surjective.bijective_of_nat_card_le
  · intro s
    let a := anchorCombination anchorSigns s
    refine ⟨anchorCombination (branchPoint R) a, ?_⟩
    rw [map_anchorCombination,show (fun i => E.coordinate (branchPoint R i)) = anchorSigns
      from funext E.coordinate_anchor]
    exact anchor_involution s
  · rw [E.twoCard,Nat.card_eq_fintype_card]
    decide +kernel

/-- Pairing against the four branch classes gives the canonical signs. -/
def chart : WeilChart P.geometric R.label where
  bits := AddEquiv.ofBijective E.coordinate E.coordinate_bijective
  equivariant g x := by
    apply signs_ext
    intro i
    change readSign (fromSigns _) i = readSign (fromSigns _) i
    rw [read_from,read_from]
    change E.pairing (actTwo P.geometric g x) (branchPoint R i) =
      readSign (fromSigns (fun j => E.pairing x (branchPoint R j))) (preimageIndex R.label g i)
    rw [read_from]
    rw [← branchPoint_action R g i, E.invariant]

theorem chart_anchored : E.chart.BranchAnchored R := E.coordinate_anchor

end BranchWeilPairing

/-- The source and neighbour charts come from the fixed geometric branch
labels on their respective R01 equations. -/
def Anchored (V : Concrete) : Prop :=
  V.left.BranchAnchored (rootData .J) ∧ V.right.BranchAnchored (rootData .B)

theorem Anchored.unique {V W : Concrete} (hV : Anchored V) (hW : Anchored W) :
    V.left = W.left ∧ V.right = W.right :=
  ⟨hV.1.unique hW.1,hV.2.unique hW.2⟩

theorem Anchored.chart_eq {V : Concrete} (hV : Anchored V)
    (E : BranchWeilPairing (rootData .J)) (F : BranchWeilPairing (rootData .B)) :
    V.left = E.chart ∧ V.right = F.chart :=
  ⟨hV.1.unique E.chart_anchored,hV.2.unique F.chart_anchored⟩

/-- The difference of the two points in a Richelot block. Both classes are
two-torsion, so the difference is their sum. -/
def pairedBranch (R : QuarticRoots P A) (p : Bool) : GeomTwo P.geometric :=
  branchPoint R (p,false) + branchPoint R (p,true)

/-- The span of the two geometric quartic blocks of a Richelot partition. -/
def BranchKernel (R : QuarticRoots P A) (x : GeomTwo P.geometric) : Prop :=
  ∃ b : Pair, x = b.1.val • pairedBranch R false + b.2.val • pairedBranch R true

private theorem pairedSigns : ∀ b : Pair,
    b.1.val • (anchorSigns (false,false) + anchorSigns (false,true)) +
    b.2.val • (anchorSigns (true,false) + anchorSigns (true,true)) = diag b := by decide +kernel

theorem WeilChart.BranchAnchored.kernel_iff {R : QuarticRoots P A}
    {W : WeilChart P.geometric R.label} (h : W.BranchAnchored R) (x : GeomTwo P.geometric) :
    BranchKernel R x ↔ sums (W.bits x) = 0 := by
  have hpair (b : Pair) :
      W.bits (b.1.val • pairedBranch R false + b.2.val • pairedBranch R true) = diag b := by
    simp only [pairedBranch,map_add,map_nsmul]
    rw [h (false,false),h (false,true),h (true,false),h (true,true)]
    exact pairedSigns b
  rw [dup_iff]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b,hpair b⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,W.bits.injective (hb.trans (hpair b).symm)⟩

section Richelot
variable {Q : OddModel} {B : Type} [Field B] [Algebra ℚ B]

/-- The polarized Richelot conclusion on points with the kernels expressed
by geometric divisor classes. Either of the two quartic blocks generates one
of the two independent classes in the kernel. -/
structure BranchRichelotData (R : QuarticRoots P A) (T : QuarticRoots Q B) where
  dual : Seven.Tower.Ambient.Duality P.geometric Q.geometric
  onto_f : Function.Surjective dual.f.f
  onto_g : Function.Surjective dual.g.f
  ker_f : ∀ x : GeomTwo P.geometric, dual.f.f x.val = 0 ↔ BranchKernel R x
  ker_g : ∀ x : GeomTwo Q.geometric, dual.g.f x.val = 0 ↔ BranchKernel T x

def BranchRichelotTheorem : Prop :=
  ∀ (P Q : OddModel) {A B : Type} [Field A] [Field B] [Algebra ℚ A] [Algebra ℚ B]
    (R : QuarticRoots P A) (T : QuarticRoots Q B),
    Certificate P Q R T → Nonempty (BranchRichelotData R T)

/-- Keep the supplied geometric maps and install the uniquely anchored charts. -/
def BranchRichelotData.realization {R : QuarticRoots P A} {T : QuarticRoots Q B}
    (G : BranchRichelotData R T) (E : BranchWeilPairing R) (F : BranchWeilPairing T) :
    Realization P Q R T where
  dual := G.dual
  onto_f := G.onto_f
  onto_g := G.onto_g
  left := E.chart
  right := F.chart
  ker_f x := (G.ker_f x).trans (E.chart_anchored.kernel_iff x)
  ker_g x := (G.ker_g x).trans (F.chart_anchored.kernel_iff x)

end Richelot

/-- The certificate and general geometric theorems give one common R01
realization with both charts anchored. -/
theorem anchoredConcrete (Iso : BranchRichelotTheorem) (Weil : BranchWeilTheorem) :
    Nonempty { V : Concrete // Anchored V } := by
  obtain ⟨G⟩ := Iso source target (rootData .J) (rootData .B) concreteCertificate
  obtain ⟨E⟩ := Weil source (rootData .J)
  obtain ⟨F⟩ := Weil target (rootData .B)
  exact ⟨⟨G.realization E F,E.chart_anchored,F.chart_anchored⟩⟩

#print axioms branchPoint_action
#print axioms WeilChart.BranchAnchored.unique
#print axioms BranchWeilPairing.chart
#print axioms Anchored.unique
#print axioms anchoredConcrete

end
end Seven.Tower.Isogeny
