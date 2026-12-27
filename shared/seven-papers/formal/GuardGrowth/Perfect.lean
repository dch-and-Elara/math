import GuardGrowth.Runs
import GuardGrowth.Five

namespace Width.GuardGrowth

open scoped BigOperators Classical

universe u

/-- The coloring and clique witnesses express the usual induced-subgraph
definition of perfection. -/
def Perfect {V : Type u} (Q : V → V → Prop) : Prop :=
  ∀ I : Finset V, ∃ K : Finset V, K ⊆ I ∧ Clique Q K ∧
    ∃ col : I → Fin K.card, ∀ a b : I, Q a.val b.val → col a ≠ col b

/-- The weighted perfect graph theorem, with integer vertex demands and
integer clique multiplicities. See STATUS.md for the external result. -/
def WeightedPerfectTheorem : Prop :=
  ∀ (V : Type u) [Fintype V] (Q : V → V → Prop),
    (∀ a b, Q a b → Q b a) → (∀ a, ¬Q a a) → Perfect Q → ∀ w : V → ℕ,
    ∃ x : Finset V → ℕ, (∀ K, x K ≠ 0 → Clique Q K) ∧
      (∀ v, w v ≤ ∑ K, if v ∈ K then x K else 0) ∧
      (↑(∑ K, x K) : ℝ) = alpha Q (fun v => w v)

def cycleRel {m : ℕ} (a b : Fin m) : Prop :=
  b.val = (a.val + 1) % m ∨ a.val = (b.val + 1) % m

def OddHole {V : Type u} (Q : V → V → Prop) : Prop :=
  ∃ m : ℕ, 5 ≤ m ∧ Odd m ∧ ∃ f : Fin m ↪ V, ∀ a b, Q (f a) (f b) ↔ cycleRel a b

def complement {V : Type u} (Q : V → V → Prop) (a b : V) : Prop := a ≠ b ∧ ¬ Q a b

/-- Strong perfect graph theorem in its forbidden induced graph direction. -/
def StrongPerfectTheorem : Prop :=
  ∀ (V : Type u) [Fintype V] (Q : V → V → Prop),
    (∀ a b, Q a b → Q b a) → (∀ a, ¬Q a a) → ¬Perfect Q → OddHole Q ∨ OddHole (complement Q)

theorem perfect_cover (WPG : WeightedPerfectTheorem.{u}) {V : Type u} [Fintype V]
    {Q : V → V → Prop} (hS : ∀ a b, Q a b → Q b a) (hI : ∀ a, ¬Q a a)
    (hP : Perfect Q) (w : V → ℕ) :
    ∃ C : CliqueCover Q (fun v => (w v : ℝ)), C.cost = alpha Q (fun v => w v) := by
  obtain ⟨x,hcl,hcov,he⟩ := WPG V Q hS hI hP w
  refine ⟨⟨fun K => x K, fun _ => Nat.cast_nonneg _, ?_, ?_⟩, ?_⟩
  · intro K hK
    exact hcl K (fun h => hK (by simp [h]))
  · intro v
    have h := hcov v
    exact_mod_cast h
  · simpa [CliqueCover.cost] using he

theorem perfect_of_card_le_four (SPG : StrongPerfectTheorem.{u}) {V : Type u} [Fintype V]
    {Q : V → V → Prop} (hS : ∀ a b, Q a b → Q b a) (hI : ∀ a, ¬Q a a) (hcard : Fintype.card V ≤ 4) :
    Perfect Q := by
  by_contra hP
  rcases SPG V Q hS hI hP with ⟨m,hm,_,f,_⟩ | ⟨m,hm,_,f,_⟩ <;>
    have hle := Fintype.card_le_of_injective f f.injective <;>
    rw [Fintype.card_fin] at hle <;> omega

private def pentagonComplement : Fin 5 ≃ Fin 5 where
  toFun i := i * 2
  invFun i := i * 3
  left_inv := by decide
  right_inv := by decide

private theorem pentagonComplement_rel : ∀ a b : Fin 5,
    cycleFive a b ↔ a ≠ b ∧ ¬ cycleRel (pentagonComplement a) (pentagonComplement b) := by
  unfold cycleFive cycleRel pentagonComplement
  decide

private theorem pentagon_rel : ∀ a b : Fin 5, cycleFive a b ↔ cycleRel a b := by
  unfold cycleFive cycleRel
  decide

theorem perfect_or_pentagon (SPG : StrongPerfectTheorem.{u}) {V : Type u} [Fintype V]
    {Q : V → V → Prop} (hS : ∀ a b, Q a b → Q b a) (hI : ∀ a, ¬Q a a) (hcard : Fintype.card V ≤ 5) :
    Perfect Q ∨ ∃ f : Fin 5 ≃ V, ∀ a b, cycleFive a b ↔ Q (f a) (f b) := by
  by_cases hP : Perfect Q
  · exact Or.inl hP
  · right
    rcases SPG V Q hS hI hP with h | h
    all_goals
      obtain ⟨m,hm,_,f,hf⟩ := h
      have hle := Fintype.card_le_of_injective f f.injective
      rw [Fintype.card_fin] at hle
      have h5 : m = 5 := by omega
      subst m
      let e : Fin 5 ≃ V := Equiv.ofBijective f
        ⟨f.injective, (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨f.injective, by rw [Fintype.card_fin]; omega⟩ |>.2⟩
    · exact ⟨e, fun a b => (pentagon_rel a b).trans (hf a b).symm⟩
    · refine ⟨pentagonComplement.trans e, ?_⟩
      intro a b
      rw [pentagonComplement_rel, ← hf]
      change _ ↔ Q (f (pentagonComplement a)) (f (pentagonComplement b))
      constructor
      · rintro ⟨hne, hc⟩
        by_contra hq
        exact hc ⟨fun he => hne (pentagonComplement.injective (f.injective he)), hq⟩
      · intro hq
        exact ⟨fun ha => hI _ (ha ▸ hq), fun h => h.2 hq⟩

section Relabel

variable {V W : Type*} [Fintype V] [Fintype W] {Q : V → V → Prop} {R : W → W → Prop}

private theorem alpha_relabel_le (f : V ≃ W) (hf : ∀ a b, Q a b ↔ R (f a) (f b))
    (w : W → ℝ) : alpha Q (fun v => w (f v)) ≤ alpha R w := by
  obtain ⟨I,hI,hs⟩ := exists_alpha Q (fun y => w (f y))
  rw [hs]
  change (∑ v ∈ I, w (f.toEmbedding v)) ≤ _
  rw [← Finset.sum_map I f.toEmbedding w]
  apply independent_le_alpha
  intro a ha b hb hab
  obtain ⟨a,ha',rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b,hb',rfl⟩ := Finset.mem_map.mp hb
  exact hI a ha' b hb' ((hf a b).mpr hab)

theorem alpha_relabel (f : V ≃ W) (hf : ∀ a b, Q a b ↔ R (f a) (f b)) (w : W → ℝ) :
    alpha Q (fun v => w (f v)) = alpha R w := by
  apply le_antisymm (alpha_relabel_le f hf w)
  simpa using alpha_relabel_le f.symm (fun a b => by simpa using (hf (f.symm a) (f.symm b)).symm)
    (fun v => w (f v))

noncomputable def CliqueCover.relabel (f : V ≃ W) (hf : ∀ a b, Q a b ↔ R (f a) (f b))
    {w : W → ℝ} (D : CliqueCover Q (fun i => w (f i))) : CliqueCover R w where
  weight K := D.weight ((Equiv.finsetCongr f).symm K)
  nonneg _ := D.nonneg _
  supported K hk := by
    obtain ⟨J,rfl⟩ := (Equiv.finsetCongr f).surjective K
    have hJ : D.weight J ≠ 0 := by simpa only [Equiv.symm_apply_apply] using hk
    intro a ha b hb hab
    obtain ⟨a,ha',rfl⟩ := Finset.mem_map.mp (show a ∈ J.map f.toEmbedding from ha)
    obtain ⟨b,hb',rfl⟩ := Finset.mem_map.mp (show b ∈ J.map f.toEmbedding from hb)
    exact (hf a b).mp (D.supported J hJ a ha' b hb' (fun h => hab (congrArg f h)))
  covers v := by
    obtain ⟨i,rfl⟩ := f.surjective v
    rw [← Equiv.sum_comp (Equiv.finsetCongr f)]
    convert D.covers i using 1
    apply Finset.sum_congr rfl
    intro J _
    have he : f i ∈ Equiv.finsetCongr f J ↔ i ∈ J := by
      change f i ∈ J.map f.toEmbedding ↔ i ∈ J
      rw [Finset.mem_map_equiv, f.symm_apply_apply]
    by_cases h : i ∈ J
    · simp only [he.mpr h, h, ite_true, Equiv.symm_apply_apply]
    · have hn : f i ∉ Equiv.finsetCongr f J := fun hi => h (he.mp hi)
      simp only [hn, h, ite_false]

theorem CliqueCover.relabel_cost (f : V ≃ W) (hf : ∀ a b, Q a b ↔ R (f a) (f b))
    {w : W → ℝ} (D : CliqueCover Q (fun i => w (f i))) :
    (D.relabel f hf).cost = D.cost := Equiv.sum_comp (Equiv.finsetCongr f).symm D.weight

end Relabel

theorem small_guard_cover (WPG : WeightedPerfectTheorem.{u}) (SPG : StrongPerfectTheorem.{u})
    {V : Type u} [Fintype V] {Q : V → V → Prop} (hS : ∀ a b, Q a b → Q b a) (hI : ∀ a, ¬Q a a)
    (hcard : Fintype.card V ≤ 5) (w : V → ℕ) :
    ∃ C : CliqueCover Q (fun v => (w v : ℝ)),
      C.cost ≤ (if Perfect Q then 1 else 5 / 4) * alpha Q (fun v => w v) := by
  split
  · rename_i hp
    obtain ⟨C,he⟩ := perfect_cover WPG hS hI hp w
    exact ⟨C, by simp [he]⟩
  · rename_i hp
    obtain ⟨f,hf⟩ := (perfect_or_pentagon SPG hS hI hcard).resolve_left hp
    let wR (i : V) : ℝ := w i
    obtain ⟨C,hC⟩ := cycleFive_cover_bound (fun i => wR (f i)) (fun i => Nat.cast_nonneg _)
    let D : CliqueCover Q wR := C.relabel f hf
    have hd : D.cost = C.cost := CliqueCover.relabel_cost (w := wR) f hf C
    refine ⟨D, ?_⟩
    change D.cost ≤ (5/4) * alpha Q wR
    rw [hd, ← alpha_relabel f hf]
    exact hC

#print axioms perfect_or_pentagon
#print axioms small_guard_cover

end Width.GuardGrowth
