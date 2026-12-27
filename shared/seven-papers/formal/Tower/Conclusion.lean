import Tower.Combined
import Tower.Branch
import Tower.RationalRank

namespace Seven.Tower.Primes.Data
open Seven.Characters Seven.Tower.Height Seven.Radicals
noncomputable section

theorem model_change (z : L) (h : originalModel z = 0) : quartic (theta z) = 0 := by
  unfold quartic theta
  unfold originalModel at h
  linear_combination (65536*z^8-458752*z^7+614400*z^6+1912832*z^5-4349696*z^4-
    1752576*z^3+7153920*z^2-559104*z-2820864)*h

def selected (u : Height.Bit) := decide (u ≠ 0)
def rep (z : L) (v : V) :=
  algebraMap ℚ L (label (selected v.1) (selected v.2.1) false false) *
    (if selected v.2.2 then 2-z^2 else 1)

variable (F : Data)

/-- Only the direction from vanishing in the group to the two possible
Kummer squareclasses is required. No independence is assumed. -/
def Detect (n : ℕ) (z : L) {T : Type} [AddCommGroup T] (labels : V →+ T) : Prop :=
  ∀ v, labels v = 0 → ∃ y ∈ ext (F.K n) z,
    y^2 = rep z v ∨ y^2 = rep z v * (-theta z)

theorem detect_injective (avoid : ¬ F.good 85121) (n : ℕ) (z : L) (h : originalModel z = 0)
    {T : Type} [AddCommGroup T] (labels : V →+ T) (detect : F.Detect n z labels) :
    Function.Injective labels := by
  have ker (v : V) (hv : labels v = 0) : v = 0 := by
    obtain ⟨y,hy,e|e⟩ := detect v hv
    · have he := F.mixed avoid n z h (selected v.1) (selected v.2.1) (selected v.2.2) y hy e
      simp [selected] at he
      exact Prod.ext he.1 (Prod.ext he.2.1 he.2.2)
    · exact (F.no_branch avoid n z h (selected v.1) (selected v.2.1) (selected v.2.2) y hy e).elim
  intro a b e
  exact sub_eq_zero.mp (ker (a-b) (by rw [map_sub,e,sub_self]))

/-- The conditional tower theorem. The two group variables must be
realized by the point group and the two-primary group at this level.
The arithmetic inputs are explicit, in particular descent data at all
rational twists, trace data, norm-step data and the squareclass test. -/
theorem tower_conclusion (avoid : ¬ F.good 85121) (m : ℕ)
    (z : L) (h : originalModel z = 0) {A : Type} [AddCommGroup A]
    (act : (F.K (m+2) ≃ₐ[ℚ] F.K (m+2)) → A →+ A)
    (id0 : act 1 = AddMonoidHom.id A)
    (law : ∀ σ τ t, act σ (act τ t) = act (σ*τ) t)
    {X : ℚ → Type} [∀ d, AddCommGroup (X d)]
    (emb : ∀ a : Cube (m+2), X (F.twist a) →+ A)
    (descend : ∀ (a : Cube (m+2)) t,
      (∀ (σ : F.K (m+2) ≃ₐ[ℚ] F.K (m+2)) (e : ℤ), σ (F.generator a) = e * F.generator a →
        act σ t = e • t) → t ∈ (emb a).range)
    [∀ d, Module.Finite ℤ (X d)]
    (cert : ∀ a : Cube (m+2), DescentAt (firstBit a) (secondBit a) (pairCount a)
      (Module.finrank ℤ (X (F.twist a))))
    {T C P : Type}
    [AddCommGroup T] [AddCommGroup C] [AddCommGroup P] [Fintype T]
    (D : Order.NormSteps m) (card : Fintype.card T = D.layer m ∅)
    (norms : T →+ High × C) (res : High × C →+ T)
    (W : TraceWitness (m+2) norms res) (labels : V →+ T) (ev : T →+ V)
    (elementary : ∀ c : C, c+c=0)
    (restrictions : ∀ w, res (encode w,0) = labels (merge w))
    (detect : F.Detect (m+2) z labels)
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
    Module.finrank ℚ (F.K (m+2)) = 2^(m+2) ∧
    Module.rank ℤ A = 0 ∧
    Fintype.card T = 2^((8*(m+2)-6)*2^m+8) ∧
    (∀ t : T, (2^(m+4) : ℕ) • t = 0) ∧
    Nonempty ((nsmulAddMonoidHom (α := T) (2^(m+3))).range ≃+ (Height.Bit × Height.Bit)) ∧
    (∃ t : T, addOrderOf t = 2^(m+4) ∧ t ∉ ⨆ i, (f i).range) := by
  exact ⟨(F.tower avoid).2.1 _, F.rank_at_level avoid (m+2) act id0 law emb descend
    (fun a => rational_zero a _ (cert a)),
    layer_from_norm_steps D card norms res W labels ev elementary restrictions
      (F.detect_injective avoid (m+2) z h labels detect) source target inc hi source_doubled
      adjointness leftNondegenerate h₁ h₂ h₃ f e hlt low⟩

end
#print axioms model_change
#print axioms detect_injective
#print axioms tower_conclusion
end Seven.Tower.Primes.Data
