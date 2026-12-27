import Characters.HeightBridge
import Tower.Quadratic

namespace Seven.Tower

open Height Seven.Characters

/-- A lower field only needs a composite through a group of exponent
dividing four. No classification of its primary part is needed. -/
def LowTrace {U : Type} [AddCommGroup U] (e : ℕ) : Prop :=
  ∃ (X : Type) (_inst : AddCommGroup X) (N : U →+ X) (R : X →+ U),
    (∀ x : X, (4:ℕ) • x = 0) ∧ ∀ u, R (N u) = (2^e : ℕ) • u

theorem LowTrace.bound {U : Type} [AddCommGroup U] {e : ℕ}
    (h : LowTrace (U := U) e) (u : U) : (2^(e+2) : ℕ) • u = 0 := by
  obtain ⟨X,inst,N,R,hx,he⟩ := h
  rw [pow_add,mul_comm,mul_smul,← he,← map_nsmul]
  exact (congrArg R (hx (N u))).trans R.map_zero

/-- Algebraic implication for n = m+2. The fields, descent and arithmetic
realization of the maps and local norm indices are separate obligations. -/
theorem layer_from_norm_steps {m : ℕ} {T C P : Type}
    [AddCommGroup T] [AddCommGroup C] [AddCommGroup P] [Fintype T]
    (D : Order.NormSteps m) (card : Fintype.card T = D.layer m ∅)
    (norms : T →+ High × C) (res : High × C →+ T)
    (W : TraceWitness (m+2) norms res) (labels : V →+ T) (ev : T →+ V)
    (elementary : ∀ c : C, c+c=0)
    (restrictions : ∀ w, res (encode w,0) = labels (merge w))
    (independent : Function.Injective labels)
    (source : (High × C) →+ (High × C) →+ P) (target : T →+ T →+ P)
    (inc : Height.Bit →+ P) (hi : Function.Injective inc)
    (source_doubled : ∀ w s, source (encode w, 0) s =
      inc (doubledPair w (halfBits s.1)))
    (adjointness : ∀ s t, source s (norms t) = target (res s) t)
    (leftNondegenerate : ∀ t₀, (∀ t, target t₀ t = 0) → t₀ = 0)
    (h₁ : ∀ t, target (labels (1,0,0)) t = inc (ev t).1)
    (h₂ : ∀ t, target (labels (0,1,0)) t = inc (ev t).2.1)
    (h₃ : ∀ t, target (labels (0,0,1)) t = inc (ev t).2.2)
    {ι : Type} {U : ι → Type} [∀ i, AddCommGroup (U i)]
    (f : ∀ i, U i →+ T) (e : ι → ℕ) (hlt : ∀ i, e i < m+2)
    (low : ∀ i, LowTrace (U := U i) (e i)) :
    Fintype.card T = 2^((8*(m+2)-6)*2^m+8) ∧
    (∀ t : T, (2^(m+4) : ℕ) • t = 0) ∧
    Nonempty ((nsmulAddMonoidHom (α := T) (2^(m+3))).range ≃+ (Height.Bit × Height.Bit)) ∧
    (∃ t : T, addOrderOf t = 2^(m+4) ∧ t ∉ ⨆ i, (f i).range) := by
  have he := label_eval_of_basis target inc labels ev h₁ h₂ h₃
  let Q := transferOfTraces norms res W labels ev elementary restrictions
    (height_adjoint_of_pairings norms res labels ev source target inc hi source_doubled
      adjointness restrictions he)
    independent (separates_of_label_pairing target inc labels ev he leftNondegenerate)
  exact ⟨card.trans D.final_order,killed Q,⟨topEquiv Q⟩,
    proper_images Q f e hlt (fun i => (low i).bound)⟩

#print axioms layer_from_norm_steps
end Seven.Tower
