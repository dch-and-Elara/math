import Extension.RankProfile
import Extension.Subspaces
import Extension.Polynomial

/-! Group gradings of integer points cut out by a linear rank function. -/
noncomputable section
open Set Journal.Weights
namespace SS3
variable {ι G K U : Type*} [Fintype ι] [AddCommGroup G] [Field K] [CharZero K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

def dimensionProfile (V : ι → Submodule K U) (J : Set ι) :=
  Module.finrank K (⨆ i ∈ J, V i : Submodule K U)

theorem dimensionProfile_bound (V : ι → Submodule K U) (w : ι → G) :
    profileBound (dimensionProfile V) w (profileImage (dimensionProfile V) w) := by
  apply (subspaceMatroid_linearModel V).rankProfileBound (c := Sigma.fst)
  · rw [dimensionProfile,iSup_univ,subspaceMatroid_rank]
  · exact subspaceMatroid_rk V

omit [CharZero K] in
theorem dimensionProfile_nonempty (V : ι → Submodule K U) (w : ι → G) :
    (profileImage (dimensionProfile V) w).Nonempty := by
  have hr : rank (subspaceMatroid V) = dimensionProfile V univ := by
    rw [dimensionProfile,iSup_univ,subspaceMatroid_rank]
  rw [profileImage_eq hr (subspaceMatroid_rk V),← sums_singletons]
  exact sums_nonempty _ _ (fun _ => singleton_nonempty _)

theorem profile_full_of_coatoms [Finite G] (V : ι → Submodule K U) (w : ι → G)
    (hr : Nat.card G ≤ 1 + dimensionProfile V univ)
    (hm : ∀ L : AddSubgroup G, IsCoatom L → ∀ g : G ⧸ L,
      dimensionProfile V ((QuotientAddGroup.mk' L ∘ w) ⁻¹' {g})ᶜ = dimensionProfile V univ) :
    profileImage (dimensionProfile V) w = univ := by
  apply (dimensionProfile_bound V w).cover (dimensionProfile_nonempty V w)
  intro H hH
  obtain ⟨L,hL,hHL⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have hz (g : G ⧸ H) :
      dimensionProfile V univ -
        dimensionProfile V ((QuotientAddGroup.mk' H ∘ w) ⁻¹' {g})ᶜ = 0 := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective H g
    apply Nat.sub_eq_zero_of_le
    rw [← hm L hL (QuotientAddGroup.mk' L a)]
    apply Submodule.finrank_mono
    refine iSup₂_mono' fun i hi => ⟨i,?_,le_rfl⟩
    intro he
    apply hi
    change QuotientAddGroup.mk' H (w i) = QuotientAddGroup.mk' H a at he
    obtain ⟨y,hy,hya⟩ := (QuotientAddGroup.mk'_eq_mk' H).mp he
    exact (QuotientAddGroup.mk'_eq_mk' L).mpr ⟨y,hHL hy,hya⟩
  apply (Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk'_surjective H)).trans
  apply hr.trans
  apply Nat.add_le_add_left
  unfold profileGain
  apply le_max_of_le_right
  simp_rw [hz]
  simp

theorem profile_polynomial_bound {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedAddMonoid R] {P : MvPolynomial ι R} (V : ι → Submodule K U) (w : ι → G)
    (hp : ∀ d, 0 ≤ P.coeff d)
    (hs : polynomialExponentSupport P = profileCounts (dimensionProfile V)) :
    profileBound (dimensionProfile V) w ((polynomialGroupGrade w P).coeff.support : Set G) := by
  rw [polynomialGroupGrade_support_eq_image hp,hs]
  exact dimensionProfile_bound V w

end SS3
