import Ising.Susceptibility

namespace Ising

open Finset
open scoped BigOperators

set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]

def translateMask (a : V) (U : Finset V) : Finset V := U.map (Equiv.addLeft a).toEmbedding

def translateSpin (a : V) : State (∅ : Finset V) (fun _ ↦ false) ≃
    State (∅ : Finset V) (fun _ ↦ false) where
  toFun s := ⟨fun x ↦ s.val (x - a), by simp [Agrees]⟩
  invFun s := ⟨fun x ↦ s.val (a + x), by simp [Agrees]⟩
  left_inv s := Subtype.ext (by funext i; simp [add_comm a i])
  right_inv s := Subtype.ext (by funext i; simp [add_comm a (i - a)])

lemma translate_obs (U : Finset V) (a : V) (s t : State (∅ : Finset V) (fun _ ↦ false)) :
    observe (translateMask a U) (translateSpin a s) =
      observe (translateMask a U) (translateSpin a t) ↔ observe U s = observe U t := by
  rw [observe_eq_iff, observe_eq_iff]
  constructor
  · intro h i hi
    have hh := h (a+i) (mem_map.mpr ⟨i, hi, rfl⟩)
    simpa [translateSpin, add_comm a i] using hh
  · intro h i hi
    obtain ⟨j, hj, hji⟩ := mem_map.mp hi
    change a+j = i at hji
    subst i
    simpa [translateSpin, add_comm a j] using h j hj

def TranslationInvariant (J : Interaction V) : Prop :=
  ∀ a i j, J.J (a+i) (a+j) = J.J i j

lemma translate_weight (J : Interaction V) (hJ : TranslationInvariant J) (a : V)
    (s : State (∅ : Finset V) (fun _ ↦ false)) :
    weight J 0 (translateSpin a s).val = weight J 0 s.val := by
  unfold weight energy
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  congr 2
  symm
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro i
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro j
  change J.J i j * spin (s.val i) * spin (s.val j) =
    J.J (a+i) (a+j) * spin (s.val (a+i-a)) * spin (s.val (a+j-a))
  rw [hJ]
  simp [add_comm a i, add_comm a j]

lemma translate_mass (J : Interaction V) (hJ : TranslationInvariant J) (a : V)
    (s : State (∅ : Finset V) (fun _ ↦ false)) :
    (zeroLaw J).mass (translateSpin a s) = (zeroLaw J).mass s := by
  change weight J 0 (translateSpin a s).val / _ = weight J 0 s.val / _
  rw [translate_weight J hJ]

lemma translate_mean (J : Interaction V) (hJ : TranslationInvariant J) (a : V)
    (f : State (∅ : Finset V) (fun _ ↦ false) → ℝ) :
    (zeroLaw J).mean f = (zeroLaw J).mean (fun s ↦ f (translateSpin a s)) := by
  unfold Law.mean
  symm
  apply Fintype.sum_equiv (translateSpin a)
  intro s
  rw [translate_mass J hJ]

lemma translate_clue (J : Interaction V) (hJ : TranslationInvariant J)
    (f : State (∅ : Finset V) (fun _ ↦ false) → ℝ)
    (hf : ∀ a s, f (translateSpin a s) = f s) (U : Finset V) (a : V) :
    clue (zeroLaw J) f (translateMask a U) = clue (zeroLaw J) f U := by
  classical
  let μ := zeroLaw J
  have hpt (s : State (∅ : Finset V) (fun _ ↦ false)) :
      μ.project (observe (translateMask a U)) (center μ f) (translateSpin a s) =
        μ.project (observe U) (center μ f) s := by
    unfold Law.project Law.fiberMass
    congr 1
    · symm
      apply Fintype.sum_equiv (translateSpin a)
      intro t
      have hmt : μ.mass (translateSpin a t) = μ.mass t := translate_mass J hJ a t
      simp only [translate_obs, hmt, center, hf]
    · symm
      apply Fintype.sum_equiv (translateSpin a)
      intro t
      have hmt : μ.mass (translateSpin a t) = μ.mass t := translate_mass J hJ a t
      simp only [translate_obs, hmt]
  unfold clue
  congr 1
  change μ.mean (fun s ↦ (μ.project (observe (translateMask a U)) (center μ f) s)^2) =
    μ.mean (fun s ↦ (μ.project (observe U) (center μ f) s)^2)
  rw [translate_mean J hJ a (fun s ↦ (μ.project (observe (translateMask a U)) (center μ f) s)^2)]
  simp only [hpt]
  rfl

noncomputable def translateLaw (U : Finset V) : Law (Finset V) where
  mass W := (∑ a : V, if translateMask a U = W then (1 : ℝ) else 0) / Fintype.card V
  nonneg W := div_nonneg (sum_nonneg (fun _ _ ↦ by split <;> norm_num)) (Nat.cast_nonneg _)
  total := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_comm (s := (univ : Finset (Finset V)))]
    simp [sum_ite_eq', nsmul_eq_mul, Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)]

lemma translateLaw_mean (U : Finset V) (f : Finset V → ℝ) :
    (translateLaw U).mean f = (∑ a : V, f (translateMask a U)) / Fintype.card V := by
  classical
  unfold translateLaw Law.mean
  simp only [div_eq_mul_inv]
  simp_rw [mul_right_comm _ ((Fintype.card V : ℝ)⁻¹), ← sum_mul, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul]
  congr 1
  simp [sum_ite_eq']

lemma translateLaw_reveal (U : Finset V) (x : V) :
    reveal (translateLaw U) x = (U.card : ℝ) / Fintype.card V := by
  unfold reveal
  rw [translateLaw_mean]
  congr 1
  let e : V ≃ V :=
    { toFun := fun a ↦ x - a
      invFun := fun a ↦ x - a
      left_inv := fun a ↦ by simp [sub_eq_add_neg, ← add_assoc]
      right_inv := fun a ↦ by simp [sub_eq_add_neg, ← add_assoc] }
  calc
    _ = ∑ i : V, if i ∈ U then (1 : ℝ) else 0 := by
      apply Fintype.sum_equiv e
      intro a
      have hx : x ∈ translateMask a U ↔ x - a ∈ U := by
        constructor
        · intro h
          obtain ⟨j, hj, hjx⟩ := mem_map.mp h
          change a+j = x at hjx
          subst x
          simpa [add_comm a j] using hj
        · intro h
          exact mem_map.mpr ⟨x-a, h, by change a+(x-a)=x; abel⟩
      simp [hx, e]
    _ = U.card := by simp [← sum_filter]

theorem translation_invariant_mask_clue (J : Interaction V)
    (hd : DSS J) (hc : MonotoneBoundaryCoupling J) (hJ : TranslationInvariant J)
    (f : State (∅ : Finset V) (fun _ ↦ false) → ℝ)
    (hf : ∀ a s, f (translateSpin a s) = f s) (U : Finset V) :
    clue (zeroLaw J) f U ≤
      min 1 ((U.card : ℝ) / Fintype.card V * matrixNorm (correlationMatrix J)) := by
  have he : jointClue (zeroLaw J) (translateLaw U) f = clue (zeroLaw J) f U := by
    rw [jointClue, translateLaw_mean]
    simp only [translate_clue J hJ f hf, sum_const, card_univ, nsmul_eq_mul]
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  rw [← he]
  exact ising_delta_clue J hd hc 0 (translateLaw U) f
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun x ↦ (translateLaw_reveal U x).le)

end Ising
