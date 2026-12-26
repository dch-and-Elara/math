import Extension.Grouped
import Extension.Blocks

/-! A group grading of a complete rank profile. No matroid is mentioned in
    the numerical conclusion, only ranks of subfamilies. -/
noncomputable section
open Set Journal.Weights
namespace SS3
variable {ι G K E : Type*} [Fintype ι] [AddCommGroup G] [Field K]

def profileCounts (f : Set ι → ℕ) : Set (ι → ℕ) :=
  {a | (∑ i, a i) = f univ ∧ ∀ J : Finset ι, ∑ i ∈ J, a i ≤ f J}

def profileImage (f : Set ι → ℕ) (w : ι → G) :=
  (fun a : ι → ℕ => ∑ i, a i • w i) '' profileCounts f

def profileGain (f : Set ι → ℕ) (w : ι → G) :=
  max ((∑ᶠ g, f (w ⁻¹' {g})) - f univ)
      (f univ - ∑ᶠ g, (f univ - f (w ⁻¹' {g})ᶜ))

def profileBound (f : Set ι → ℕ) (w : ι → G) (S : Set G) : Prop :=
  Nat.card (periods S) * (1 + profileGain f (periodQuotient S ∘ w)) ≤ S.ncard

variable [Finite E] {M : Matroid E} {f : Set ι → ℕ} {c : E → ι}

omit [Finite E] in
theorem profileCounts_eq (hr : rank M = f univ)
    (he : ∀ J : Set ι, rk M (c ⁻¹' J) = f J) :
    profileCounts f = groupedFeasible M c := by
  ext a
  simp only [profileCounts,groupedFeasible,Set.mem_ofPred_eq,he,hr]

omit [Finite E] [Fintype ι] [AddCommGroup G] in
theorem profileGain_eq (hr : rank M = f univ)
    (he : ∀ J : Set ι, rk M (c ⁻¹' J) = f J) (w : ι → G) :
    profileGain f w = spread M (fun e => {w (c e)}) := by
  have hmax (g : G) : rk M (fibre (fun e => {w (c e)}) g) = f (w ⁻¹' {g}) := by
    rw [← he]
    congr 1
    ext e
    simp [fibre,eq_comm]
  have hmin (g : G) : mandatory M (fun e => {w (c e)}) g = f univ - f (w ⁻¹' {g})ᶜ := by
    rw [mandatory,hr,← he (w ⁻¹' {g})ᶜ]
    congr 2
    ext e
    simp
  rw [profileGain,spread,upperExcess,lowerExcess,mass,hr,
    finsum_congr hmax, finsum_congr hmin]

theorem profileImage_eq (hr : rank M = f univ)
    (he : ∀ J : Set ι, rk M (c ⁻¹' J) = f J) (w : ι → G) :
    profileImage f w = basisSums M (w ∘ c) := by
  rw [profileImage,profileCounts_eq hr he,groupedFeasible_image_eq_basisSums]

theorem LinearModel.rankProfileBound [CharZero K] (hm : LinearModel M K)
    (hr : rank M = f univ) (he : ∀ J : Set ι, rk M (c ⁻¹' J) = f J) (w : ι → G) :
    profileBound f w (profileImage f w) := by
  let W (e : E) : Set G := {w (c e)}
  have h := hm.twoSided (W := W) (fun _ => singleton_nonempty _) (fun _ => finite_singleton _)
  have hs : profileImage f w = sums M W :=
    (profileImage_eq hr he w).trans (sums_singletons M (w ∘ c)).symm
  rw [profileBound, hs,profileGain_eq hr he]
  unfold TwoSided quotientSpread at h
  have eq : project (periodQuotient (sums M W)) W =
      fun e => {(periodQuotient (sums M W) ∘ w) (c e)} := funext fun _ => image_singleton
  rw [← eq]
  exact h

omit [Fintype ι] in
theorem profileBound.cover [Finite G] {w : ι → G} {S : Set G}
    (h : profileBound f w S) (hn : S.Nonempty)
    (hm : ∀ L : AddSubgroup G, L ≠ ⊤ →
      Nat.card (G ⧸ L) ≤ 1 + profileGain f (QuotientAddGroup.mk' L ∘ w)) :
    S = univ := by
  apply full_of_all_quotients hn
  rintro L hL rfl
  apply (hm _ hL).trans
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := periods S))
  exact h.trans_eq (ncard_eq_card_periods_mul _)

end SS3
