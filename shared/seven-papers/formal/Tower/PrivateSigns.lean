import Tower.SignAction

namespace Seven.Tower.SignAction
open Seven.Characters IntermediateField Seven.Tower.Primes.Data

/-- We need only the restriction of a valuation to nonzero elements
of the base field, extended arbitrarily outside that set. -/
structure Place (K : IntermediateField ℚ L) where
  ord : L → ℤ
  one : ord 1 = 0
  mul : ∀ {x y : L}, x ∈ K → y ∈ K → x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y

variable {I : Type} {K : IntermediateField ℚ L} {r : I → L}

lemma Place.product (v : Place K) {x : I → L} (h : ∀ i, x i ∈ K) (hn : ∀ i, x i ≠ 0)
    (s : Finset I) : v.ord (∏ i ∈ s, x i) = ∑ i ∈ s, v.ord (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,v.mul (h i)
      (K.prod_mem fun j _ => h j) (hn i) (Finset.prod_ne_zero_iff.mpr fun j _ => hn j),ih]

def Separating (K : IntermediateField ℚ L) (a : I → L) : Prop :=
  ∀ i, ∃ v : Place K, v.ord (a i) = 1 ∧ ∀ j, j ≠ i → v.ord (a j) = 0

lemma independent (sq : ∀ i, r i ^ 2 ∈ K) (ne : ∀ i, r i ≠ 0)
    (sep : Separating K (fun i => r i ^ 2))
    (s : Finset I) (h : ∏ i ∈ s, r i ∈ K) : s = ∅ := by
  classical
  by_contra hne
  obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp hne
  obtain ⟨v,h1,h0⟩ := sep i
  have hn : ∏ j ∈ s, r j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => ne j)
  have e := v.product sq (fun j => pow_ne_zero _ (ne j)) s
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => h0 j hj),h1,
    Finset.prod_pow, pow_two,v.mul h h hn hn] at e
  omega

/-- An actual automorphism of the algebraic closure with any prescribed
signs on the selected products, fixing the old field pointwise. -/
theorem arbitrary [Fintype I] (sq : ∀ i, r i ^ 2 ∈ K) (ne : ∀ i, r i ≠ 0)
    (sep : Separating K (fun i => r i ^ 2)) (u : I → Bit) :
    ∃ σ ∈ K.fixingSubgroup, ∀ i, σ (r i) = (sign (u i) : L) * r i := by
  apply lift K r sq u
  intro s h
  rw [independent sq ne sep s h,Finset.sum_empty]

/-- A quadratic lift changes the square of a Frobenius by the sign of
the *product* of two conjugate radicals. No control of the two remaining
conjugates is required to prescribe this one incoming bit. -/
theorem square_action (σ τ : Aut) (t : L) (e : Bit)
    (hτ : τ (t^2) = t^2) (hs : τ (t * σ t) = (sign e : L)*(t * σ t)) (ht : t ≠ 0) :
    (σ*τ) ((σ*τ) t) = (sign e : L) * σ (σ t) := by
  rw [map_mul] at hs
  rw [map_pow] at hτ
  change σ (τ (σ (τ t))) = _
  rw [← map_intCast σ,← map_mul]
  apply congrArg σ
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hτ with hh|hh
  · rw [hh] at hs ⊢
    apply mul_left_cancel₀ ht
    linear_combination hs
  · rw [hh] at hs ⊢
    rw [map_neg,map_neg]
    apply mul_left_cancel₀ ht
    linear_combination hs

theorem prescribe [Fintype I] (σ : Aut) (sq : ∀ i, r i ^ 2 ∈ K) (ne : ∀ i, r i ≠ 0)
    (stable : ∀ i, σ (r i ^ 2) ∈ K)
    (sep : Separating K (fun i => r i ^ 2 * σ (r i ^ 2))) (u : I → Bit) :
    ∃ g : Aut, (∀ x ∈ K, g x = σ x) ∧ ∀ i, g (g (r i)) = (sign (u i) : L) * σ (σ (r i)) := by
  let z i := r i * σ (r i)
  have hz : (fun i => z i ^ 2) = (fun i => r i ^ 2 * σ (r i ^ 2)) := by
    funext i
    rw [map_pow]
    exact mul_pow _ _ _
  have hK : ∀ i, z i ^ 2 ∈ K := by
    intro i
    change (fun j => z j ^ 2) i ∈ K
    rw [hz]
    exact K.mul_mem (sq i) (stable i)
  have hn (i) : z i ≠ 0 := mul_ne_zero (ne i) ((map_ne_zero_iff _ σ.injective).mpr (ne i))
  obtain ⟨τ,hτ,act⟩ := arbitrary hK hn (hz.symm ▸ sep) u
  have fixed := (mem_fixingSubgroup_iff K τ).mp hτ
  refine ⟨σ*τ,fun x hx => congrArg σ (fixed x hx),fun i => ?_⟩
  exact square_action σ τ _ _ (fixed _ (sq i)) (act i) (ne i)

#print axioms prescribe
end Seven.Tower.SignAction
