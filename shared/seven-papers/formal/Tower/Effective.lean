import Tower.Conclusion
import Tower.NormMain
import Tower.PlaneValues

namespace Seven.Tower.Primes.Data
open Seven.Characters Seven.Tower.Height Seven.Radicals
noncomputable section
variable (F : Data)

/-- The top order, the three binary character coordinates and the doubled
pairing formula follow from the local norm and alternating plane data. -/
theorem tower_effective (avoid : ¬ F.good 85121) (m : ℕ)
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
    {Y : ℕ → ℚ → Type} [∀ n d, AddCommGroup (Y n d)]
    (H : Norm.Inputs F Y m)
    {C P : Type} [AddCommGroup C] [AddCommGroup P]
    (norms : (Y (m+2) 1) →+ High × C) (res : High × C →+ (Y (m+2) 1))
    (W : TraceWitness (m+2) norms res) (labels : V →+ (Y (m+2) 1))
    (elementary : ∀ c : C, c+c=0)
    (restrictions : ∀ w, res (encode w,0) = labels (merge w))
    (detect : F.Detect (m+2) z labels)
    (source : (High × C) →+ (High × C) →+ P) (target : (Y (m+2) 1) →+ (Y (m+2) 1) →+ P)
    (values : TopPair.BinaryValues P) (blocks : TopPair.Blocks source)
    (adjointness : ∀ s t, source s (norms t) = target (res s) t)
    (leftNondegenerate : ∀ t₀, (∀ t, target t₀ t = 0) → t₀ = 0)
    {ι : Type} {U : ι → Type} [∀ i, AddCommGroup (U i)]
    (f : ∀ i, U i →+ (Y (m+2) 1)) (e : ι → ℕ) (hlt : ∀ i, e i < m+2)
    (low : ∀ i, LowTrace (U := U i) (e i)) :
    Module.finrank ℚ (F.K (m+2)) = 2^(m+2) ∧
    Module.rank ℤ A = 0 ∧
    Nat.card (Y (m+2) 1) = 2^((8*(m+2)-6)*2^m+8) ∧
    (∀ t : (Y (m+2) 1), (2^(m+4) : ℕ) • t = 0) ∧
    Nonempty ((nsmulAddMonoidHom (α := (Y (m+2) 1)) (2^(m+3))).range ≃+ (Height.Bit × Height.Bit)) ∧
    (∃ t : (Y (m+2) 1), addOrderOf t = 2^(m+4) ∧ t ∉ ⨆ i, (f i).range) := by
  letI : Finite (Y (m+2) 1) := (H.top avoid).1
  letI := Fintype.ofFinite (Y (m+2) 1)
  obtain ⟨ev,h₁,h₂,h₃⟩ := TopPair.coordinates values labels target
  rw [Nat.card_eq_fintype_card]
  exact F.tower_conclusion avoid m z h act id0 law emb descend cert
    (H.steps avoid) (H.top_bridge avoid) norms res W labels ev elementary
    restrictions detect source target values.inc values.inj (TopPair.standard values blocks)
    adjointness leftNondegenerate h₁ h₂ h₃ f e hlt low

end
#print axioms tower_effective
end Seven.Tower.Primes.Data
