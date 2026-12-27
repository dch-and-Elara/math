import Tower.NormTransport
import Tower.SignAction

open NumberField IntermediateField
namespace Seven.Tower.Primes.Data
noncomputable section
attribute [local instance] normNumberField
variable (D : Data) (n : ℕ)

abbrev Gamma := (D.K n).fixingSubgroup

open scoped Classical in
def stepSign (g : D.Gamma n) : Bool := decide (g.val (D.radical n) ≠ D.radical n)

theorem sign_ker (g : D.Gamma n) :
    D.stepSign n g = false ↔ g.val ∈ (D.K (n+1)).fixingSubgroup := by
  classical
  simp only [stepSign,decide_eq_false_iff_not,ne_eq,not_not]
  constructor
  · intro h
    apply (mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    change x ∈ IntermediateField.adjoin ℚ ((D.K n : Set L) ∪ {D.radical n}) at hx
    refine adjoin_induction ℚ (motive := fun t _ => g.val t = t) ?_ (fun a => g.val.commutes a)
      (fun _ _ _ _ ha hb => by rw [map_add,ha,hb])
      (fun _ _ ha => by rw [map_inv₀,ha])
      (fun _ _ _ _ ha hb => by rw [map_mul,ha,hb]) hx
    rintro t (ht|ht)
    · exact (mem_fixingSubgroup_iff _ _).mp g.property _ ht
    rw [Set.mem_singleton_iff.mp ht]; exact h
  · exact fun e => (mem_fixingSubgroup_iff _ _).mp e _ (Seven.Radicals.root _ _)

theorem sign_nontrivial (avoid : ¬ D.good 85121) :
    ∃ g : D.Gamma n, D.stepSign n g = true := by
  classical
  have no := ((D.tower avoid).2.2.1 n).1
  rw [← InfiniteGalois.fixedField_fixingSubgroup (D.K n),mem_fixedField_iff] at no
  push Not at no
  obtain ⟨g,hg,hn⟩ := no
  exact ⟨⟨g,hg⟩,decide_eq_true hn⟩

theorem sign_action (g : D.Gamma n) :
    g.val (D.radical n) = if D.stepSign n g then -D.radical n else D.radical n := by
  classical
  have he : g.val (D.radical n) ^ 2 = D.radical n ^ 2 := by
    rw [← map_pow,D.sq_radical,g.val.commutes]
  unfold stepSign
  by_cases h : g.val (D.radical n) = D.radical n
  · simp [h]
  simp [(eq_or_eq_neg_of_sq_eq_sq _ _ he).resolve_left h]

theorem sign_mul (avoid : ¬ D.good 85121) (g h : D.Gamma n) :
    D.stepSign n (g*h) = (D.stepSign n g ^^ D.stepSign n h) := by
  have ne : D.radical n ≠ 0 := fun e => ((D.tower avoid).2.2.1 n).1
    (e.symm ▸ (D.K n).zero_mem)
  have hn : D.radical n ≠ -D.radical n := by
    intro ht
    have hz : 2 * D.radical n = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp ht
    exact ne ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have e := D.sign_action n (g*h)
  change g.val (h.val (D.radical n)) = _ at e
  rw [D.sign_action n h] at e
  cases eg : D.stepSign n g <;> cases eh : D.stepSign n h <;>
    cases ep : D.stepSign n (g*h) <;> first | rfl | simp [eh,D.sign_action n g,eg,ep] at e
  all_goals exfalso; first | exact hn e | exact hn e.symm

abbrev AllPlaces := InfinitePlace (D.K n) ⊕ FinitePlace (D.K n)

/-- The absolute Galois group of the actual lower field with its
Krull topology. Local restriction maps use chosen extensions of places. -/
def sites (Gv : D.AllPlaces n → Type) (r : ∀ v, Gv v → D.Gamma n) : Norm.Sites where
  G := D.Gamma n
  group := inferInstance
  top := inferInstance
  V := D.AllPlaces n
  Gv := Gv
  res := r

end
#print axioms sign_ker
#print axioms sign_nontrivial
#print axioms sign_mul
end Seven.Tower.Primes.Data
