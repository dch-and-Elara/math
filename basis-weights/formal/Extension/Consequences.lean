import Extension.Multiplicity
import Extension.Geometry
import Extension.Survival
import Extension.Specializations
import Extension.Projection

/-! A power bound for multiplicities and simultaneous numerical obstructions to coverage. -/
open Set Journal.Weights
namespace SS3

private theorem choose_ratio {m n b : ℕ} (h : n ≤ m) (hb : b ≤ n) :
    m^b * n.choose b ≤ n^b * m.choose b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hi := ih (by omega)
    have hl : m * (n - b) ≤ n * (m - b) := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm m n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right b h) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos b)
    rw [mul_assoc, mul_assoc (n ^ _), Nat.choose_succ_right_eq, Nat.choose_succ_right_eq,
      pow_succ,pow_succ]
    calc
      _ = (m ^ b * n.choose b) * (m * (n - b)) := by ac_rfl
      _ ≤ (n ^ b * m.choose b) * (n * (m - b)) := Nat.mul_le_mul hi hl
      _ = _ := by ac_rfl

variable {E G ι : Type*} [AddCommGroup G]

/-- Integer form of the exponential bound, including the case of budget zero. -/
theorem Robust.exponential {M : Matroid E} [M.Finite] {W : E → Set G} {b : ℕ}
    (h : Robust M W b) (hr : 0 < rank M) (s : G) :
    M.E.ncard^b ≤ {B : Finset E | Hits M W s B}.ncard * (M.E.ncard - rank M)^b := by
  have hb := h.budget_le_corank hr
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hb)
  refine (choose_ratio (Nat.sub_le _ _) hb).trans ?_
  rw [mul_comm _ ((M.E.ncard - rank M)^b),mul_assoc]
  exact Nat.mul_le_mul_left _ (h.choose_le_ncard_hits_mul s)

theorem profileBound.missing [Finite G] {f : Set ι → ℕ} {w : ι → G} {S : Set G}
    (h : profileBound f w S) (hn : S.Nonempty) {s : G} (hs : s ∉ S) :
    ∃ L : AddSubgroup G, L ≠ ⊤ ∧
      profileGain f (QuotientAddGroup.mk' L ∘ w) + 2 ≤ Nat.card (G ⧸ L) := by
  by_contra! hc
  apply hs
  rw [h.cover hn (fun L hL => by have := hc L hL; omega)]
  exact mem_univ _


theorem LinearModel.exponential [Finite G] [Nontrivial G] {K : Type*} [Field K] [CharZero K]
    {M : Matroid E} [M.Finite] {W : E → Set G} {b : ℕ} (h : LinearModel M K)
    (hv : Valid W) (hr : Nat.card G - 1 ≤ rank M) (hd : CoatomDeletionFullRank M W b) (s : G) :
    M.E.ncard^b ≤ {B : Finset E | Hits M W s B}.ncard * (M.E.ncard - rank M)^b := by
  have hg : 1 < Nat.card G := Finite.one_lt_card
  exact (h.robust_of_coatom_deletion_full_rank hv hr hd).exponential (by omega) s

variable [Fintype ι] [Finite G]

theorem dimensionProfile_missing {K U : Type*} [Field K] [CharZero K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (V : ι → Submodule K U) (w : ι → G) {s : G} (hs : s ∉ profileImage (dimensionProfile V) w) :
    ∃ L : AddSubgroup G, L ≠ ⊤ ∧
      profileGain (dimensionProfile V) (QuotientAddGroup.mk' L ∘ w) + 2 ≤ Nat.card (G ⧸ L) :=
  (dimensionProfile_bound V w).missing (dimensionProfile_nonempty V w) hs

theorem projections_full {K U : Type*} [Field K] [CharZero K] [AddCommGroup U]
    [Module K U] [FiniteDimensional K U] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (π : (i : ι) → U →ₗ[K] V i) (w : ι → G) (hr : Nat.card G ≤ 1 + projectionRankProfile π univ)
    (hm : ∀ L : AddSubgroup G, IsCoatom L → ∀ g : G ⧸ L,
      projectionRankProfile π ((QuotientAddGroup.mk' L ∘ w) ⁻¹' {g})ᶜ = projectionRankProfile π univ) :
    profileImage (projectionRankProfile π) w = univ := by
  rw [projectionRankProfile_eq_dimensionProfile] at *
  exact profile_full_of_coatoms _ _ hr hm

theorem chords_full {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (A : ι → Set U) (w : ι → G) (hr : Nat.card G ≤ 1 + minkowskiDirectionRank A univ)
    (hm : ∀ L : AddSubgroup G, IsCoatom L → ∀ g : G ⧸ L,
      minkowskiDirectionRank A ((QuotientAddGroup.mk' L ∘ w) ⁻¹' {g})ᶜ = minkowskiDirectionRank A univ) :
    (fun a : ι → ℕ => ∑ i, a i • w i) '' chordCounts A = univ := by
  rw [chordCounts_eq]
  exact profile_full_of_coatoms (fun i => vectorSpan ℝ (A i)) w hr hm

end SS3
