import Wild.Scalar

noncomputable section
open Module LinearMap
namespace Wild
variable {K L E : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup E] [Module K E] [Module L E] [IsScalarTower K L E]
  [FiniteDimensional K L] [FiniteDimensional K E]

set_option maxHeartbeats 1600000

/-- A critical pair with excess at least the true stabilizer degree. -/
theorem critical {W H : Submodule K E} {J : Submodule K L}
    (hd : finrank K L ∣ finrank K W) (hH : H ≤ W)
    (hprod : ∀ a ∈ J, ∀ x ∈ H, a • x ∈ W)
    (hs : finrank K W + finrank K (scalars L W) ≤ finrank K H + finrank K J) :
    J ≤ (scalars L W).toSubalgebra.toSubmodule := by
  by_contra bad
  let b := finrank K (scalars L W)
  have hb : 0 < b := finrank_pos
  let P := fun X : Submodule K E => X < W ∧ ∃ A : Submodule K L,
    finrank K W + b ≤ finrank K X + finrank K A ∧ ∀ a ∈ A, ∀ x ∈ X, a • x ∈ W
  have hne : H ≠ W := by
    intro h
    subst H
    exact bad fun _ ha => hprod _ ha
  obtain ⟨X,⟨hx,A,hsum,hax⟩,hmax⟩ :=
    maxNat P (fun X => finrank K X) (fun X _ => X.finrank_le)
      ⟨H,lt_of_le_of_ne hH hne,J,hs,hprod⟩
  let F := IntermediateField.adjoin K (A : Set L)
  have haf : A ≤ F.toSubalgebra.toSubmodule := fun _ ha =>
    IntermediateField.subset_adjoin K _ ha
  have hf : finrank K A ≤ finrank K F := Submodule.finrank_mono haf
  have hdF : finrank K F ∣ finrank K W :=
    dvd_trans ⟨finrank F L, (finrank_mul_finrank K F L).symm⟩ hd
  have hlt := Submodule.finrank_lt_finrank_of_lt hx
  have hmov : ¬ F ≤ scalars L X := by
    intro h
    have := gap (divides h) hdF hlt
    omega
  have hmove : ¬ ∀ a ∈ A, ∀ x ∈ X, a • x ∈ X :=
    fun h => hmov (IntermediateField.adjoin_le_iff.mpr fun a ha => h a ha)
  simp only [not_forall, exists_prop] at hmove
  obtain ⟨a,ha,x,hx',hout⟩ := hmove
  let g := ray K L x
  let Y := X ⊔ A.map g
  let C := A ⊓ X.comap g
  have hy : X < Y := lt_of_le_not_ge le_sup_left
    (fun h => hout (h (Submodule.mem_sup_right ⟨a,ha,rfl⟩)))
  have hyw : Y ≤ W := sup_le hx.le <| by
    rintro _ ⟨d,hd',rfl⟩
    exact hax d hd' x hx'
  have hcy : ∀ c ∈ C, ∀ y ∈ Y, c • y ∈ W := by
    intro c hc y h
    obtain ⟨u,hu,_,⟨d,hd',rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    change c • (u + d • x) ∈ W
    rw [smul_add, smul_comm c d]
    exact W.add_mem (hax c hc.1 u hu) (hax d hd' _ hc.2)
  have hyEq : Y = W := by
    by_contra h
    have hdim : finrank K Y + finrank K C = finrank K X + finrank K A := grow X A g
    exact (Submodule.finrank_lt_finrank_of_lt hy).not_ge
      (hmax Y ⟨lt_of_le_of_ne hyw h,C,by rw [hdim]; exact hsum,hcy⟩)
  let T := F.toSubalgebra.toSubmodule
  let Z := X ⊔ T.map g
  have hwz : W ≤ Z := by
    rw [← hyEq]
    exact sup_le_sup le_rfl (Submodule.map_mono haf)
  have hz : F ≤ scalars L Z := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro d hd' z h
    obtain ⟨u,hu,_,⟨e,he,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    change d • (u + e • x) ∈ Z
    rw [smul_add, ← mul_smul]
    exact Z.add_mem (hwz (hax d hd' u hu))
      (Submodule.mem_sup_right ⟨d*e,F.mul_mem (haf hd') he,rfl⟩)
  have heq : W = Z := by
    by_contra h
    have hgap := gap hdF (divides hz) (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne hwz h))
    have hdim : finrank K Z + finrank K (T ⊓ X.comap g : Submodule K L) =
        finrank K X + finrank K F := grow X T g
    omega
  rw [← heq] at hz
  have hsmall : finrank K F ≤ b :=
    Submodule.finrank_mono (show F.toSubalgebra.toSubmodule ≤
      (scalars L W).toSubalgebra.toSubmodule from fun _ h => hz h)
  omega
end Wild
