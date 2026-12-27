import Width.BlockTheta
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

open scoped Matrix BigOperators

namespace Width

variable {S T A D H : Type*} [Fintype D] [Fintype H]

/-- On a zero projection, give that source a private orthogonal unit vector. -/
theorem normalized_projections [Fintype S] (Q : S → S → Prop) (h : D → ℝ)
    (p : S → D → ℝ) (a : S → ℝ)
    (hq : ∀ s t, Q s t → s ≠ t)
    (hh : h ⬝ᵥ h = 1) (hp : ∀ s, h ⬝ᵥ p s = a s)
    (hself : ∀ s, p s ⬝ᵥ p s = a s)
    (horth : ∀ s t, Q s t → p s ⬝ᵥ p t = 0) :
    ∃ (h' : D ⊕ S → ℝ) (w : S → D ⊕ S → ℝ),
      h' ⬝ᵥ h' = 1 ∧ (∀ s, w s ⬝ᵥ w s = 1) ∧
      (∀ s t, Q s t → w s ⬝ᵥ w t = 0) ∧ (∀ s, (h' ⬝ᵥ w s)^2 = a s) := by
  classical
  let e : S → S → ℝ := fun s i => if i = s then 1 else 0
  have he : ∀ s t, e s ⬝ᵥ e t = if s = t then 1 else 0 := by
    intro s t
    simp [e, dotProduct, eq_comm]
  let w : S → D ⊕ S → ℝ := fun s =>
    if a s = 0 then Sum.elim 0 (e s)
    else Sum.elim ((Real.sqrt (a s))⁻¹ • p s) 0
  have hnon : ∀ s, 0 ≤ a s := fun s => hself s ▸ dot_self_nonneg (p s)
  have hsqrt : ∀ s, (Real.sqrt (a s))^2 = a s := fun s => Real.sq_sqrt (hnon s)
  have hne : ∀ s, a s ≠ 0 → Real.sqrt (a s) ≠ 0 :=
    fun s hs => (Real.sqrt_pos.2 ((hnon s).lt_of_ne hs.symm)).ne'
  refine ⟨Sum.elim h 0, w, by simp [sumElim_dotProduct_sumElim, hh], ?_, ?_, ?_⟩
  · intro s
    by_cases hs : a s = 0
    · simp [w, hs, sumElim_dotProduct_sumElim, he]
    · simp only [w, hs, ite_false, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero,
        smul_dotProduct, dotProduct_smul, hself, smul_eq_mul]
      calc
        _ = (Real.sqrt (a s))⁻¹ * ((Real.sqrt (a s))⁻¹ * (Real.sqrt (a s))^2) := by rw [hsqrt]
        _ = 1 := by field_simp [hne s hs]
  · intro s t hst
    by_cases hs : a s = 0 <;> by_cases ht : a t = 0 <;>
      simp [w, hs, ht, sumElim_dotProduct_sumElim, he, hq s t hst, horth s t hst,
        smul_dotProduct, dotProduct_smul]
  · intro s
    by_cases hs : a s = 0
    · simp [w, hs, sumElim_dotProduct_sumElim]
    · simp only [w, hs, ite_false, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero,
        dotProduct_smul, hp, smul_eq_mul]
      calc
        _ = ((Real.sqrt (a s))⁻¹ * (Real.sqrt (a s))^2)^2 := by rw [hsqrt]
        _ = (Real.sqrt (a s))^2 := by field_simp [hne s hs]
        _ = a s := hsqrt s

/-- Squared overlaps are propagated by the outgoing tensor projections.
    This is the witness construction in the weighted theta inequality. -/
theorem theta_witness_push [Fintype S]
    (Q : S → S → Prop) (Q' : T → T → Prop) (r : A → A → Prop)
    (out : S → Finset (T × A)) {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ)
    (hq : ∀ s t, Q s t → s ≠ t)
    (hlegal : ∀ s t p q, p ∈ out s → q ∈ out t → (s ≠ t ∨ p ≠ q) →
      (s = t ∨ Q s t) → r p.2 q.2 → Q' p.1 q.1)
    (h : D → ℝ) (v : T → D → ℝ) (hh : h ⬝ᵥ h = 1)
    (hv : ∀ t, v t ⬝ᵥ v t = 1) (horth : ∀ t z, Q' t z → v t ⬝ᵥ v z = 0) :
    ∃ (h' : (D × H) ⊕ S → ℝ) (w : S → (D × H) ⊕ S → ℝ),
      h' ⬝ᵥ h' = 1 ∧ (∀ s, w s ⬝ᵥ w s = 1) ∧
      (∀ s t, Q s t → w s ⬝ᵥ w t = 0) ∧
      ∀ s, (h' ⬝ᵥ w s)^2 = τ⁻¹ * ∑ p ∈ out s, (h ⬝ᵥ v p.1)^2 := by
  classical
  let h₀ : D × H → ℝ := fun i => h i.1 * Rep.handle i.2
  let U : T × A → D × H → ℝ := fun p i => v p.1 i.1 * Rep.vector p.2 i.2
  let p : S → D × H → ℝ := fun s => projection h₀ (fun q : out s => U q.val)
  let a : S → ℝ := fun s => ∑ q : out s, (h₀ ⬝ᵥ U q.val)^2
  have hi : ∀ q, U q ⬝ᵥ U q = 1 := by
    intro q
    simp [U, dot_tensor, hv, Rep.unit]
  have ho : ∀ s t q q', q ∈ out s → q' ∈ out t → (s ≠ t ∨ q ≠ q') →
      (s = t ∨ Q s t) → U q ⬝ᵥ U q' = 0 := by
    intro s t q q' h₁ h₂ hd hs
    simp only [U, dot_tensor]
    by_cases ht : r q.2 q'.2
    · rw [horth _ _ (hlegal s t q q' h₁ h₂ hd hs ht), zero_mul]
    · rw [Rep.orthogonal _ _ ht, mul_zero]
  have hp : ∀ s, h₀ ⬝ᵥ p s = a s := fun s => dot_projection _ _
  have hf : ∀ s, p s ⬝ᵥ p s = a s := by
    intro s
    apply projection_dot_self
    · exact fun q => hi q.val
    · intro q q' hq'
      exact ho s s q.val q'.val q.property q'.property
        (.inr (fun he => hq' (Subtype.ext he))) (.inl rfl)
  have hg : ∀ s t, Q s t → p s ⬝ᵥ p t = 0 := by
    intro s t hst
    apply projections_orthogonal
    intro q q'
    exact ho s t q.val q'.val q.property q'.property (.inl (hq s t hst)) (.inr hst)
  have h₀unit : h₀ ⬝ᵥ h₀ = 1 := by simp [h₀, dot_tensor, hh, Rep.handle_unit]
  obtain ⟨h',w,hh',hw,hwo,hcoeff⟩ := normalized_projections Q h₀ p a hq h₀unit hp hf hg
  refine ⟨h',w,hh',hw,hwo, fun s => (hcoeff s).trans ?_⟩
  simp [a, h₀, U, dot_tensor, mul_pow, Rep.overlap, mul_comm, Finset.mul_sum]
  exact Finset.sum_attach (out s) (fun i => τ⁻¹ * (h ⬝ᵥ v i.1)^2)

end Width

