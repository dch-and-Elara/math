import Tower.UniformFreshCoordinates
import Tower.UniformFrameBridge
import Tower.PacketFamily

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.FixedField
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.Curves
noncomputable section

section Comparison
variable {C : Norm.Coeff rational} {h : Compatible C} {a : Side} {d : ℤ}
  {E : Etale h a d} {p : ℕ} {M : Type} [CommGroup M]

/-- The odd-degree Kummer comparison before coordinates are chosen.
The chart is the quartic projection of the norm kernel. The factor
count includes the rational zero root. -/
structure LocalEtaleKummer (E : Etale h a d) (hp : p.Prime) (m : ℕ) (res : Class a →* M) where
  chart : LocalH C (place ⟨p,.inr hp⟩) ≃+ Additive M
  natural : ∀ x, chart (localH (place ⟨p,.inr hp⟩) h x) = Additive.ofMul (res (E.e x).toMul)
  index : (twice (LocalPts C (place ⟨p,.inr hp⟩))).range.index = 2^(m-1)

section NormKernel
variable {K₀ : Type} [Field K₀] (N : M →* Sq K₀)

def localNormKernel : Subgroup (Sq K₀ × M) :=
  ((MonoidHom.fst (Sq K₀) M) * N.comp (MonoidHom.snd (Sq K₀) M)).ker

def localQuarticProjection : localNormKernel N ≃* M where
  toFun x := x.val.2
  invFun z := ⟨(N z,z),sq_id _⟩
  left_inv x := by
    have h : x.val.1 * N x.val.2 = 1 := x.property
    exact Subtype.ext (Prod.ext ((sq_eq _ _).mp h).symm rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Use the full étale norm-kernel description with a distinguished
rational root, and eliminate that component in Lean. -/
def LocalEtaleKummer.ofNormKernel {hp : p.Prime} {m : ℕ} {res : Class a →* M}
    (chart : LocalH C (place ⟨p,.inr hp⟩) ≃+ Additive (localNormKernel N))
    (natural : ∀ x, (chart (localH (place ⟨p,.inr hp⟩) h x)).toMul.val.2 = res (E.e x).toMul)
    (index : (twice (LocalPts C (place ⟨p,.inr hp⟩))).range.index = 2^(m-1)) :
    LocalEtaleKummer E hp m res where
  chart := chart.trans (localQuarticProjection N).toAdditive
  natural x := congrArg Additive.ofMul (natural x)
  index := index

end NormKernel

def LocalEtaleKummer.fresh {hp : p.Prime} {m : ℕ} {res : Class a →* M}
    (A : LocalEtaleKummer E hp m res) {N : Type} [CommGroup N] (c : M ≃* N) : Fresh E p N where
  prime := hp
  e := A.chart.trans c.toAdditive
  restrict := c.toMonoidHom.comp res
  natural x := congrArg c.toAdditive (A.natural x)

end Comparison

section Prime
variable {B : Built} (F : FullPrimeFamily B) {p : ℕ} (hp : F.family.D.good p)

abbrev inertProjection := sqMap (inertFactor F hp).place.embed

abbrev splitProjection :=
  (sqMap (markedFactor F hp).place.embed).prod (sqMap (otherFactor F hp).place.embed)

def inertSquares : Sq (inertFactor F hp).place.L ≃* Coord := by
  let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
  exact (inertFactor F hp).coordEquiv (good_odd F hp)

def splitSquares : (Sq (markedFactor F hp).place.L × Sq (otherFactor F hp).place.L) ≃* SplitCoord := by
  let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
  exact ((markedFactor F hp).coordEquiv (good_odd F hp)).prodCongr ((otherFactor F hp).coordEquiv (good_odd F hp))

theorem inertSquares_restrict :
    (inertSquares F hp).toMonoidHom.comp (inertProjection F hp) = (inertFactor F hp).restrict := rfl

theorem splitSquares_restrict : (splitSquares F hp).toMonoidHom.comp (splitProjection F hp) =
    (markedFactor F hp).restrict.prod (otherFactor F hp).restrict := rfl

/-- A choice of the common quadratic completion, identifying the
unmarked component with the marked one by an isomorphism of integers. -/
structure MarkedRoots where
  σ : (markedFactor F hp).place.Ring ≃+* (markedFactor F hp).place.Ring
  involution : ∀ x, σ (σ x) = x
  identify : (otherFactor F hp).place.Ring ≃+* (markedFactor F hp).place.Ring
  factors : (markedTraceFrame F hp σ involution (identify (intoRing (otherFactor F hp).place thetaB))).polynomial =
    monicQuintic .B (1 : (markedFactor F hp).place.Ring)

def MarkedRoots.frame (R : MarkedRoots F hp) : @Frame p ⟨F.family.D.prime p hp⟩ :=
  markedPacketFrame F hp R.σ R.involution (R.identify (intoRing (otherFactor F hp).place thetaB)) R.factors

end Prime

section Batch
variable {B : Built} (F : FullPrimeFamily B) (EJ : OldEvaluation .J) (EB : OldEvaluation .B)
  {n : ℕ} (f : Index n → ℕ) (d : ℤ) (t : ℚ) (good : ∀ i, F.family.D.good (f i))

/-- Inputs for one twist before any coordinate or matrix choices.
Old images and local Kummer identifications are those of the same
two actual Jacobians. -/
structure CompletionBatch where
  twist_eq : (d : ℚ) = t
  I : Input t
  j : Etale (twisted_compatible t) .J d
  b : Etale (RicNeighbor.twisted_compatible t) .B d
  jOld : ∀ l, j.oldImage l = EJ.image d l
  bOld : ∀ l, b.oldImage l = EB.image d l
  first : ∀ i, LocalEtaleKummer j (F.family.D.prime _ (good i)) 2 (inertProjection F (good i))
  second : ∀ i, LocalEtaleKummer b (F.family.D.prime _ (good i)) 3 (splitProjection F (good i))

variable {F EJ EB f d t good}

theorem CompletionBatch.nonzero (A : CompletionBatch F EJ EB f d t good) : d ≠ 0 := by
  intro e
  exact A.I.nonzero (A.twist_eq ▸ (by simp [e] : (d : ℚ) = 0))

theorem CompletionBatch.separable (A : CompletionBatch F EJ EB f d t good) (a : Side) (i : Index n) :
    let _ : Fact (f i).Prime := ⟨F.family.D.prime _ (good i)⟩
    (monicQuintic a (d : ℚ_[f i])).Separable := by
  let _ : Fact (f i).Prime := ⟨F.family.D.prime _ (good i)⟩
  exact monic_separable_of a _ (mul_ne_zero (Nat.cast_ne_zero.mpr (by cases a <;> decide))
    (pow_ne_zero _ (Int.cast_ne_zero.mpr A.nonzero)))

def CompletionBatch.toPacket (A : CompletionBatch F EJ EB f d t good) (N : FamilyNorms F) :
    PacketBatch F EJ EB f d t good where
  twist_eq := A.twist_eq
  I := A.I
  j := A.j
  b := A.b
  jOld := A.jOld
  bOld := A.bOld
  J i := (A.first i).fresh (inertSquares F (good i))
  H i := (A.second i).fresh (splitSquares F (good i))
  jl i := by
    let _ : Fact (f i).Prime := ⟨F.family.D.prime _ (good i)⟩
    exact (inertSquares_restrict F (good i)).trans (N (f i) (good i)).inert_coordinates
  jsize i := (A.first i).index
  coords := batchBCoordinates F f good N
  bl i := (splitSquares_restrict F (good i)).trans (batchBCoordinates_map F f good N i).symm
  bsize i := (A.second i).index
  norm _ := rfl
  residue := batchBCoordinates_residue F f good N

end Batch

#print axioms LocalEtaleKummer.fresh
#print axioms LocalEtaleKummer.ofNormKernel
#print axioms CompletionBatch.toPacket
end
end Seven.Tower.Uniform
