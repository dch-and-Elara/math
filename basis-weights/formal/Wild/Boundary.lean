import Wild.AllRanks

/-! The small-characteristic cases of the graph construction in Section 1.3. -/
open Module LinearMap
noncomputable section
namespace Wild.Inseparable

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  (d : Derivation K L L) {t : L}

private theorem eval_second (ht : d t = 1) (a b c : K) :
    d (d (a • (1:L) + b • t + c • (t*t))) = c • (1+1:L) := by
  simp [d.leibniz,ht]

private theorem coefficients_three [FiniteDimensional K L] (hd : finrank K L = 3)
    (ht : d t = 1) (h2 : (1:L)+1 ≠ 0) (x : L) :
    ∃ a b c : K, a • (1:L) + b • t + c • (t*t) = x := by
  let v : Fin 3 → L := ![1,t,t*t]
  have hi : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_three] at ha
    change a 0 • (1:L) + a 1 • t + a 2 • (t*t) = 0 at ha
    have hc := eval_second d ht (a 0) (a 1) (a 2)
    rw [ha, map_zero, map_zero] at hc
    have h₂ := (smul_eq_zero.mp hc.symm).resolve_right h2
    rw [h₂,zero_smul,add_zero] at ha
    have h₁ : a 1 = 0 := by
      have hb := congrArg d ha
      simp [ht] at hb
      exact hb
    rw [h₁,zero_smul,add_zero] at ha
    have h₀ := (smul_eq_zero.mp ha).resolve_right one_ne_zero
    intro i
    fin_cases i <;> assumption
  have hc : Fintype.card (Fin 3) = finrank K L := by rw [Fintype.card_fin,hd]
  let e := basisOfLinearIndependentOfCardEqFinrank hi hc
  have he := e.sum_repr x
  rw [Fin.sum_univ_three, show (⇑e) = v from
    coe_basisOfLinearIndependentOfCardEqFinrank hi hc] at he
  exact ⟨e.repr x 0,e.repr x 1,e.repr x 2,he⟩

/-- The second derivative vanishes on the degree-two rational function example. -/
theorem second_two (x : RF 2) : dt 2 (dt 2 x) = 0 := by
  let v : Fin 2 → RF 2 := ![1,RatFunc.X]
  have hi : LinearIndependent (Base 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_two] at ha
    change a 0 • (1:RF 2) + a 1 • RatFunc.X = 0 at ha
    have h₁ := congrArg (dt 2) ha
    simp [dt_X] at h₁
    rw [h₁,zero_smul,add_zero] at ha
    exact Fin.forall_fin_two.mpr ⟨(smul_eq_zero.mp ha).resolve_right one_ne_zero,h₁⟩
  have hc : Fintype.card (Fin 2) = finrank (Base 2) (RF 2) := by rw [Fintype.card_fin,degree]
  let e := basisOfLinearIndependentOfCardEqFinrank hi hc
  have he := e.sum_repr x
  rw [Fin.sum_univ_two, show (⇑e) = v from
    coe_basisOfLinearIndependentOfCardEqFinrank hi hc] at he
  rw [← he]
  simp [v,dt_X]

/-- The invertible shear subtracting a multiple of the second coordinate. -/
def shear (u : L) : (Fin 2 → L) ≃ₗ[L] (Fin 2 → L) where
  toFun z := ![z 0 - u * z 1,z 1]
  invFun z := ![z 0 + u * z 1,z 1]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp; ring
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp

private theorem shear_image (ht : d t = 1) (h2 : (2:L) ≠ 0) (a b c : K) :
    shear (t^2 / 2) (point d (a • (1:L) + b • t + c • (t*t))) =
      ![a • (1:L) + b • t,(c+c) • (1:L)] := by
  change ![a • (1:L) + b • t + c • (t*t) -
      t^2 / 2 * d (d (a • (1:L) + b • t + c • (t*t))),
      d (d (a • (1:L) + b • t + c • (t*t)))] = _
  rw [eval_second d ht]
  congr 1
  · simp only [Algebra.smul_def]
    field_simp
    ring
  · simp only [add_smul,smul_add]

/-- The image of the graph is exactly (K + Kt) × K in characteristic three. -/
theorem shear_three (z : Fin 2 → RF 3) :
    z ∈ changeBasis (plane (dt 3)) (shear ((RatFunc.X : RF 3)^2 / 2)) ↔
    (∃ a b : Base 3, z 0 = a • (1:RF 3) + b • RatFunc.X) ∧
    (∃ c : Base 3, z 1 = c • (1:RF 3)) := by
  have h2 : (2:RF 3) ≠ 0 := by
    change (↑(2:ℕ) : RF 3) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff (RF 3) 3]
    decide
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    obtain ⟨a,b,c,rfl⟩ := coefficients_three (dt 3) (degree 3) (dt_X 3)
      (by rw [one_add_one_eq_two]; exact h2) x
    change (∃ a' b' : Base 3, shear _ (point (dt 3) _) 0 = _) ∧
      (∃ c' : Base 3, shear _ (point (dt 3) _) 1 = _)
    rw [shear_image (dt 3) (dt_X 3) h2]
    exact ⟨⟨a,b,rfl⟩,⟨c+c,rfl⟩⟩
  · rintro ⟨⟨a,b,ha⟩,⟨c,hc⟩⟩
    let v := a • (1:RF 3) + b • RatFunc.X + (c / 2) • (RatFunc.X * RatFunc.X)
    refine ⟨point (dt 3) v,⟨v,rfl⟩,?_⟩
    change shear ((RatFunc.X : RF 3)^2 / 2) (point (dt 3) v) = z
    unfold v
    rw [shear_image (dt 3) (dt_X 3) h2]
    have hn : (2 : Base 3) ≠ 0 := by
      intro h
      exact h2 (by simpa only [map_ofNat,map_zero] using congrArg (algebraMap (Base 3) (RF 3)) h)
    rw [show c / 2 + c / 2 = c by rw [← two_mul,mul_div_cancel₀ _ hn]]
    exact funext (Fin.forall_fin_two.mpr ⟨ha.symm,hc.symm⟩)

end Wild.Inseparable
