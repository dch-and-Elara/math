import Affine.LexSwitch

namespace Affine.FiniteAlphabet

set_option linter.unusedSectionVars false

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [DecidableEq A] [DecidableEq B]

theorem lexSwitch_branches (high low : A) (b : B) (j : Fin 3) (x : Fin 3 → A × B) :
    lexSwitch high low b j x =
      if (x 2).1 = high then
        if (x 0).1 = low then pointIndicator high (x 1).1 * pointIndicator b (x j).2 else 1
      else pointIndicator high (x 0).1 * pointIndicator high (x 1).1 * pointIndicator b (x j).2 := by
  rw [lexSwitch_apply]
  by_cases h₂ : (x 2).1 = high <;> by_cases h₀ : (x 0).1 = low <;>
    simp [switchAmplitude, pointIndicator, h₂,h₀]

theorem lexSwitch_bool (high low : A) (b : B) (j : Fin 3) : BoolValued (lexSwitch high low b j) := by
  intro x
  rw [lexSwitch_branches]
  by_cases ha : (x 0).1 = high <;> by_cases hb' : (x 1).1 = high <;>
    by_cases hc : (x j).2 = b <;> split_ifs <;> simp [pointIndicator,ha,hb',hc]

variable [LinearOrder A] [OrderBot A] [OrderTop A] [Nontrivial A]
variable [LinearOrder B] [OrderTop B]

@[instance_reducible] def lexFactorOrder : LinearOrder (A × B) :=
  LinearOrder.lift' (toLex : A × B ≃ A ×ₗ B) toLex.injective

private theorem top_indicator_mono {X : Type*} [DecidableEq X] [LinearOrder X] [OrderTop X] :
    Monotone (pointIndicator (⊤ : X)) := by
  intro x y h
  by_cases hx : x = ⊤
  · have hy : y = ⊤ := eq_top_iff.mpr (hx ▸ h)
    simp [pointIndicator,hx,hy]
  · by_cases hy : y = ⊤ <;> simp [pointIndicator,hx,hy]

private theorem top_indicator_nonneg {X : Type*} [DecidableEq X] [LE X] [OrderTop X] (x : X) :
    0 ≤ pointIndicator (⊤ : X) x := by
  by_cases h : x = ⊤ <;> simp [pointIndicator,h]

private theorem top_indicator_le_one {X : Type*} [DecidableEq X] [LE X] [OrderTop X] (x : X) :
    pointIndicator (⊤ : X) x ≤ 1 := by
  by_cases h : x = ⊤ <;> simp [pointIndicator,h]

private theorem lex_top_product_mono :
    @Monotone (A × B) ℝ (lexFactorOrder (A := A) (B := B)).toPreorder _
      (fun z => pointIndicator (⊤ : A) z.1 * pointIndicator (⊤ : B) z.2) := by
  intro u v h
  change pointIndicator (⊤ : A) u.1 * pointIndicator (⊤ : B) u.2 ≤
    pointIndicator (⊤ : A) v.1 * pointIndicator (⊤ : B) v.2
  change toLex u ≤ toLex v at h
  rcases Prod.Lex.toLex_le_toLex.mp h with ht|⟨he,hb⟩
  · have hn : u.1 ≠ ⊤ := ne_top_of_lt ht
    simp [pointIndicator,hn]
    positivity
  · rw [he]
    exact mul_le_mul_of_nonneg_left (top_indicator_mono hb) (top_indicator_nonneg _)

theorem lexSwitch_common_priority (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    OrderedCoordinates (fun _ => lexFactorOrder (A := A) (B := B))
      (lexSwitch (⊤ : A) ⊥ (⊤ : B) j) := by
  intro i x u v h
  have h' : toLex u ≤ toLex v := h
  obtain ⟨ha,hb⟩ := Prod.Lex.toLex_le_toLex'.mp h'
  have ht := top_indicator_mono ha
  have hprod := lex_top_product_mono h
  have nz (w : Fin 3 → A × B) :
      0 ≤ lexSwitch (⊤ : A) ⊥ (⊤ : B) j w ∧ lexSwitch (⊤ : A) ⊥ (⊤ : B) j w ≤ 1 := by
    rcases lexSwitch_bool (⊤ : A) ⊥ (⊤ : B) j w with h|h <;> simp [h]
  fin_cases i
  · change lexSwitch (⊤ : A) ⊥ (⊤ : B) j (Function.update x 0 u) ≤
      lexSwitch _ _ _ j (Function.update x 0 v)
    rcases hj with rfl|rfl
    · rcases lt_or_eq_of_le ha with hlt|heq
      · have hnt : u.1 ≠ ⊤ := ne_top_of_lt hlt
        have hnb : v.1 ≠ ⊥ := ne_bot_of_gt hlt
        by_cases hz : (x 2).1 = ⊤
        · have hv : lexSwitch (⊤ : A) ⊥ (⊤ : B) 0 (Function.update x 0 v) = 1 := by
            simp [lexSwitch_branches,hz,hnb]
          rw [hv]
          exact (nz _).2
        · have hu : lexSwitch (⊤ : A) ⊥ (⊤ : B) 0 (Function.update x 0 u) = 0 := by
            simp [lexSwitch_branches,hz,hnt,pointIndicator]
          rw [hu]
          exact (nz _).1
      · have hb' := top_indicator_mono (hb heq)
        simp only [lexSwitch_branches, Function.update_self,
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), heq]
        split_ifs <;> first
          | exact mul_le_mul_of_nonneg_left hb' (top_indicator_nonneg _)
          | exact mul_le_mul_of_nonneg_left hb'
              (mul_nonneg (top_indicator_nonneg _) (top_indicator_nonneg _))
          | exact le_rfl
    · simp only [lexSwitch_branches, Function.update_self,
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      by_cases hz : (x 2).1 = ⊤
      · by_cases hv : v.1 = ⊥
        · have hu : u.1 = ⊥ := le_bot_iff.mp (hv ▸ ha)
          simp [hz,hu,hv]
        · by_cases hu : u.1 = ⊥
          · simp only [hz,hu,hv,ite_true,ite_false]
            simpa using mul_le_mul (top_indicator_le_one (x 1).1)
              (top_indicator_le_one (x 1).2) (top_indicator_nonneg _) zero_le_one
          · simp [hz,hu,hv]
      · simp only [hz,ite_false]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ht (top_indicator_nonneg _)) (top_indicator_nonneg _)
  · change lexSwitch (⊤ : A) ⊥ (⊤ : B) j (Function.update x 1 u) ≤
      lexSwitch _ _ _ j (Function.update x 1 v)
    rcases hj with rfl|rfl
    · simp only [lexSwitch_branches, Function.update_self,
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      split_ifs <;> first
        | exact mul_le_mul_of_nonneg_right ht (top_indicator_nonneg _)
        | exact le_rfl
        | exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht (top_indicator_nonneg _)) (top_indicator_nonneg _)
    · simp only [lexSwitch_branches, Function.update_self,
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      split_ifs <;> first
        | exact hprod
        | exact le_rfl
        | rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (top_indicator_nonneg _)
  · change lexSwitch (⊤ : A) ⊥ (⊤ : B) j (Function.update x 2 u) ≤
      lexSwitch _ _ _ j (Function.update x 2 v)
    have hu : u.1 = ⊤ → v.1 = ⊤ := fun h => eq_top_iff.mpr (h ▸ ha)
    have hbfix (w : A × B) : (Function.update x 2 w j).2 = (x j).2 := by
      rcases hj with rfl|rfl <;> simp
    simp only [lexSwitch_branches, Function.update_self, hbfix,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    by_cases h₁ : u.1 = ⊤
    · simp [h₁,hu h₁]
    · by_cases h₂ : v.1 = ⊤
      · by_cases h₀ : (x 0).1 = ⊥
        · have hne : (⊥ : A) ≠ ⊤ := by
            intro he
            obtain ⟨a,b,hn⟩ := exists_pair_ne A
            exact hn (le_antisymm (le_top.trans (he ▸ bot_le)) (le_top.trans (he ▸ bot_le)))
          have hzero : pointIndicator (⊤ : A) ⊥ = 0 := by simp [pointIndicator,hne]
          simp only [h₁,h₂,h₀,ite_false,ite_true,hzero,zero_mul]
          exact mul_nonneg (top_indicator_nonneg _) (top_indicator_nonneg _)
        · simp only [h₁,h₂,h₀,ite_false,ite_true]
          have h : pointIndicator (⊤ : A) (x 0).1 * pointIndicator (⊤ : A) (x 1).1 ≤ 1 := by
            simpa using mul_le_mul (top_indicator_le_one (x 0).1)
              (top_indicator_le_one (x 1).1) (top_indicator_nonneg _) zero_le_one
          simpa using mul_le_mul h (top_indicator_le_one (x j).2)
            (top_indicator_nonneg _) zero_le_one
      · simp [h₁,h₂]

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.lexSwitch_common_priority
