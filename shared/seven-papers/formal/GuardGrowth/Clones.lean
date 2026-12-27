import GuardGrowth.Fractional
import Mathlib.Logic.Equiv.Basic

namespace Width.GuardGrowth

open scoped Classical BigOperators

variable {V : Type*} [Fintype V] {Q : V → V → Prop}

private theorem indexed_kappa_le {J : Type*} [Fintype J] {w : V → ℝ}
    (cl : J → Finset V) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hcl : ∀ j, x j ≠ 0 → Clique Q (cl j))
    (hcov : ∀ v, w v ≤ ∑ j, if v ∈ cl j then x j else 0) :
    kappa Q w ≤ ∑ j, x j := by
  let C : CliqueCover Q w :=
    { weight := indexedWeight cl x
      nonneg := fun K => Finset.sum_nonneg (fun j _ => by split; exact hx j; exact le_rfl)
      supported := by
        intro K hn
        by_contra hK
        apply hn
        apply Finset.sum_eq_zero
        intro j _
        split
        · rename_i he
          exact by_contradiction (fun h => hK (he ▸ hcl j h))
        · rfl
      covers := fun v => by rw [indexedWeight_incidence]; exact hcov v }
  exact (kappa_le C).trans_eq (indexedWeight_sum cl x)

def cloneRel (Q : V → V → Prop) (U : V → Type*) (x y : Sigma U) : Prop :=
  Q x.1 y.1

variable (U : V → Type*) [∀ v, Fintype (U v)]

theorem project_kappa (hq : ∀ u v, Q u v → u ≠ v) :
    kappa Q (fun v => Fintype.card (U v)) ≤ kappa (cloneRel Q U) (fun _ => 1) := by
  apply le_kappa (fun _ => zero_le_one)
  intro D
  apply indexed_kappa_le (fun K : Finset (Sigma U) => K.image Sigma.fst) D.weight D.nonneg
  · intro K hn v hv w hw hne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    exact D.supported K hn _ hx _ hy (fun he => hne (congrArg Sigma.fst he))
  intro v
  have he : (Fintype.card (U v) : ℝ) = ∑ _ : U v, (1 : ℝ) := by simp
  rw [he]
  apply le_trans (Finset.sum_le_sum (fun a _ => D.covers ⟨v,a⟩))
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro K _
  by_cases hn : D.weight K = 0
  · simp [hn]
  by_cases h : ∃ a : U v, (⟨v,a⟩ : Sigma U) ∈ K
  · obtain ⟨a,ha⟩ := h
    rw [Finset.sum_eq_single a]
    · have hv : v ∈ K.image Sigma.fst := Finset.mem_image.mpr ⟨⟨v,a⟩,ha,rfl⟩
      rw [ite_eq_left ha,ite_eq_left hv]
    · intro b _ hba
      apply ite_eq_right
      intro hb
      have hne : (⟨v,b⟩ : Sigma U) ≠ ⟨v,a⟩ := by simpa using hba
      exact hq v v (D.supported _ hn _ hb _ ha hne) rfl
    · simp
  · push Not at h
    simp only [h,ite_false,Finset.sum_const_zero]
    split
    · exact D.nonneg _
    · rfl

variable [∀ v, Nonempty (U v)]

/-- Uniform choice of one clone in every group. Swapping two values at
one coordinate pairs their incidence sums. -/
private theorem uniform_choice (v : V) (a : U v) (c : ℝ) :
    (∑ f : ∀ i, U i, if f v = a then c else 0) =
      Fintype.card (∀ i, U i) * c / Fintype.card (U v) := by
  let z (b : U v) := ∑ f : ∀ i, U i, if f v = b then c else 0
  have he (b : U v) : z b = z a := by
    let d : ∀ i, U i ≃ U i := Function.update (fun i => Equiv.refl (U i)) v (Equiv.swap a b)
    let e : (∀ i, U i) ≃ (∀ i, U i) := Equiv.piCongrRight d
    have h (f : ∀ i, U i) : e f v = b ↔ f v = a := by
      change d v (f v) = b ↔ _
      simp only [d,Function.update_self]
      exact ⟨fun h => (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_left a b).symm),
        fun h => by rw [h,Equiv.swap_apply_left]⟩
    unfold z
    rw [← Equiv.sum_comp e (fun f => if f v = b then c else 0)]
    simp only [h]
  apply (eq_div_iff (by exact_mod_cast (Fintype.card_pos (α := U v)).ne')).mpr
  calc
    _ = ∑ _ : U v, z a := by simp [z,mul_comm]
    _ = ∑ b : U v, z b := Finset.sum_congr rfl (fun b _ => (he b).symm)
    _ = _ := by unfold z; rw [Finset.sum_comm]; simp

theorem lift_kappa :
    kappa (cloneRel Q U) (fun _ => 1) ≤ kappa Q (fun v => Fintype.card (U v)) := by
  apply le_kappa (fun _ => Nat.cast_nonneg _)
  intro C
  let J := Finset V × (∀ i, U i)
  let cl (p : J) : Finset (Sigma U) := p.1.image (fun v => ⟨v,p.2 v⟩)
  let N : ℝ := Fintype.card (∀ i, U i)
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  let x (p : J) : ℝ := C.weight p.1 / N
  have hcost : ∑ p : J, x p = C.cost := by
    rw [Fintype.sum_prod_type]
    unfold CliqueCover.cost
    apply Finset.sum_congr rfl
    intro K _
    simp only [x,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hN.ne'
  rw [← hcost]
  apply indexed_kappa_le cl x (fun p => div_nonneg (C.nonneg _) hN.le)
  · rintro ⟨K,f⟩ hn a ha b hb hab
    have hk : C.weight K ≠ 0 := fun he => hn (by simp [x,he])
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact C.supported _ hk i hi j hj (fun he => hab (by subst j; rfl))
  · rintro ⟨v,a⟩
    have hmem (K : Finset V) (f : ∀ i, U i) : (⟨v,a⟩ : Sigma U) ∈ cl (K,f) ↔ v ∈ K ∧ f v = a := by
      constructor
      · intro h
        obtain ⟨w,hw,hwe⟩ := Finset.mem_image.mp h
        have h' : w = v := congrArg Sigma.fst hwe
        subst w
        exact ⟨hw,by simpa using hwe⟩
      · rintro ⟨hv,he⟩
        exact Finset.mem_image.mpr ⟨v,hv,by simp [he]⟩
    rw [Fintype.sum_prod_type]
    have hv : 0 < (Fintype.card (U v) : ℝ) := by exact_mod_cast Fintype.card_pos
    apply le_trans ((one_le_div hv).mpr (C.covers v))
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro K _
    by_cases hk : v ∈ K
    · simp only [hmem,hk,true_and,ite_true,x]
      rw [uniform_choice]
      change C.weight K / _ ≤ N * (C.weight K / N) / _
      rw [mul_div_cancel₀ _ hN.ne']
    · simp [hmem,hk]

theorem clone_kappa (hq : ∀ u v, Q u v → u ≠ v) :
    kappa (cloneRel Q U) (fun _ => 1) = kappa Q (fun v => Fintype.card (U v)) :=
  le_antisymm (lift_kappa U) (project_kappa U hq)

omit [∀ v, Nonempty (U v)] in
theorem clone_alpha : alpha (cloneRel Q U) (fun _ => 1) = alpha Q (fun v => Fintype.card (U v)) := by
  let full (I : Finset V) := Finset.univ.filter (fun x : Sigma U => x.1 ∈ I)
  have count (I : Finset V) :
      (∑ _ ∈ full I, (1 : ℝ)) = ∑ v ∈ I, (Fintype.card (U v) : ℝ) := by
    rw [show full I = Finset.univ.filter (fun x : Sigma U => x.1 ∈ I) by rfl,Finset.sum_filter,
      Fintype.sum_sigma]
    conv_rhs => rw [show I = Finset.univ.filter (· ∈ I) by ext; simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ I <;> simp [hv]
  apply le_antisymm
  · obtain ⟨J,hJ,hval⟩ := exists_alpha (cloneRel Q U) (fun _ => 1)
    have hI : Independent Q (J.image Sigma.fst) := by
      intro u hu v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
      exact hJ _ hx _ hy
    rw [hval]
    apply le_trans _ (independent_le_alpha _ hI)
    rw [← count]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => zero_le_one)
    exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem _ hx⟩
  · obtain ⟨I,hI,hval⟩ := exists_alpha Q (fun v => (Fintype.card (U v) : ℝ))
    rw [hval,← count]
    exact independent_le_alpha _ (fun _ hx _ hy =>
      hI _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2)

abbrev PrefixClones {A S : Type*} (E : Edges A S) (n : ℕ) (s t : S) (i : ℕ)
    (v : CutState E n s t i) := Segment E 0 i s v.val

theorem prefix_clone_values {A S : Type*} [Fintype A] [Fintype S] {r : A → A → Prop}
    {E : Edges A S} {n : ℕ} {s t : S} (C : Code r E n s t) (hr : ∀ a, r a a) (i : ℕ) :
    let K := cloneRel (cutGuard r i) (PrefixClones E n s t i)
    alpha K (fun _ => 1) = cutAlpha r E n s t i ∧ kappa K (fun _ => 1) = cutKappa r E n s t i := by
  have : ∀ v, Nonempty (PrefixClones E n s t i v) := fun v => reach_nonempty_segment v.property.1
  exact ⟨clone_alpha (PrefixClones E n s t i),
    clone_kappa (PrefixClones E n s t i) (cutGuard_irreflexive C hr i)⟩

#print axioms clone_kappa
#print axioms prefix_clone_values

end Width.GuardGrowth
