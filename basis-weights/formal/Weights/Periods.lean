import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

namespace Journal.Weights

open Set

variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

/-- The additive stabilizer of a set under translation. -/
def periods (S : Set G) : AddSubgroup G where
  carrier := {h | ∀ x, x + h ∈ S ↔ x ∈ S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    change ∀ x, x + a ∈ S ↔ x ∈ S at ha
    change ∀ x, x + b ∈ S ↔ x ∈ S at hb
    simpa only [add_assoc] using (hb (x + a)).trans (ha x)
  neg_mem' := by
    intro a ha x
    change ∀ x, x + a ∈ S ↔ x ∈ S at ha
    simpa using (ha (x + -a)).symm

@[simp] theorem mem_periods {S : Set G} {h : G} :
    h ∈ periods S ↔ ∀ x, x + h ∈ S ↔ x ∈ S := Iff.rfl

def Aperiodic (S : Set G) : Prop := ∀ h ∈ periods S, h = 0

theorem mem_periods_iff_image_eq {S : Set G} {h : G} :
    h ∈ periods S ↔ (fun x => x + h) '' S = S := by
  constructor
  · intro hh
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mem_periods.mp hh y).mpr hy
    · intro hx
      have he : x - h + h = x := sub_add_cancel x h
      have hm : x - h + h ∈ S := by rwa [he]
      exact ⟨x - h, (mem_periods.mp hh (x - h)).mp hm, he⟩
  · intro he
    apply mem_periods.mpr
    intro x
    constructor
    · intro hx
      rw [← he] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      simpa only [add_right_cancel hyx] using hy
    · intro hx
      rw [← he]
      exact ⟨x, hx, rfl⟩

theorem mem_periods_of_translate_subset {S : Set G} (hS : S.Finite) {h : G}
    (hclosed : ∀ x ∈ S, x + h ∈ S) : h ∈ periods S := by
  apply mem_periods_iff_image_eq.mpr
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ hS
  · rintro _ ⟨x, hx, rfl⟩
    exact hclosed x hx
  · rw [Set.ncard_image_of_injective _ (fun _ _ he => add_right_cancel he)]

theorem finite_periods {S : Set G} (hS : S.Finite) (hne : S.Nonempty) : Finite (periods S) := by
  obtain ⟨s, hs⟩ := hne
  let : Finite S := hS
  let f : periods S → S := fun h => ⟨s + h, (mem_periods.mp h.property s).mpr hs⟩
  exact Finite.of_injective f fun a b h => Subtype.ext (add_left_cancel (congrArg Subtype.val h))

/-- Quotient map by the full translation stabilizer of `S`. -/
abbrev periodQuotient (S : Set G) : G →+ G ⧸ periods S := QuotientAddGroup.mk' (periods S)

theorem mem_image_periodQuotient {S : Set G} {x : G} :
    periodQuotient S x ∈ periodQuotient S '' S ↔ x ∈ S := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨h, hh, rfl⟩ := (QuotientAddGroup.mk'_eq_mk' (periods S)).mp hyx
    exact (mem_periods.mp hh y).mpr hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem aperiodic_image_periodQuotient (S : Set G) : Aperiodic (periodQuotient S '' S) := by
  intro h hh
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective (periods S) h
  have hg : g ∈ periods S := mem_periods.mpr fun x => by
    simpa only [← map_add, mem_image_periodQuotient] using
      mem_periods.mp hh (periodQuotient S x)
  exact (QuotientAddGroup.mk'_eq_mk' (periods S)).mpr
    ⟨-g, (periods S).neg_mem hg, add_neg_cancel g⟩ |>.trans (map_zero (periodQuotient S))

/-- Each occupied quotient fibre is a torsor for the stabilizer. Choosing one
    representative per fibre gives the product cardinality of the original set. -/
theorem ncard_eq_card_periods_mul (S : Set G) :
    S.ncard = Nat.card (periods S) * (periodQuotient S '' S).ncard := by
  classical
  let q := periodQuotient S
  let T := q '' S
  let repr : T → G := fun y => Classical.choose y.property
  have hrepr (y : T) : repr y ∈ S ∧ q (repr y) = y.val := Classical.choose_spec y.property
  let f : periods S × T → S := fun p =>
    ⟨repr p.2 + p.1, (mem_periods.mp p.1.property _).mpr (hrepr p.2).1⟩
  have hzero (h : periods S) : q h = 0 := by
    have he : q 0 = q h := (QuotientAddGroup.mk'_eq_mk' (periods S)).mpr
      ⟨h, h.property, zero_add _⟩
    rw [← he, map_zero]
  have hf (p : periods S × T) : q (f p).val = p.2.val := by
    change q (repr p.2 + p.1) = p.2.val
    rw [map_add, hzero, add_zero, (hrepr p.2).2]
  have hinj : Function.Injective f := by
    rintro ⟨h, y⟩ ⟨k, z⟩ he
    have hyz : y = z := Subtype.ext ((hf (h, y)).symm.trans
      ((congrArg (fun x : S => q x.val) he).trans (hf (k, z))))
    subst z
    have hhk : h = k := Subtype.ext (add_left_cancel (congrArg Subtype.val he))
    subst k
    rfl
  have hsurj : Function.Surjective f := by
    intro s
    let y : T := ⟨q s, ⟨s, s.property, rfl⟩⟩
    obtain ⟨h, hh, he⟩ := (QuotientAddGroup.mk'_eq_mk' (periods S)).mp (hrepr y).2
    exact ⟨(⟨h, hh⟩, y), Subtype.ext he⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- The set of test points needed to lift any period seen after projection. -/
def periodTestSet (T : Set G) : Set G :=
  T ∪ {x | ∃ s ∈ T, ∃ t ∈ T, ∃ u ∈ T, s + (t - u) = x}

theorem finite_periodTestSet {T : Set G} (hT : T.Finite) : (periodTestSet T).Finite := by
  apply hT.union
  let : Finite T := hT
  have he : {x | ∃ s ∈ T, ∃ t ∈ T, ∃ u ∈ T, s + (t - u) = x} =
      Set.range (fun p : T × T × T => p.1.val + (p.2.1.val - p.2.2.val)) := by
    ext x
    constructor
    · rintro ⟨s, hs, t, ht, u, hu, he⟩
      exact ⟨(⟨s, hs⟩, ⟨t, ht⟩, ⟨u, hu⟩), he⟩
    · rintro ⟨⟨s, t, u⟩, he⟩
      exact ⟨s, s.property, t, t.property, u, u.property, he⟩
  rw [he]
  exact Set.finite_range _

theorem aperiodic_image_of_injOn_periodTestSet (q : G →+ Q) {T : Set G}
    (hT : T.Finite) (hne : T.Nonempty) (ha : Aperiodic T) (hq : InjOn q (periodTestSet T)) :
    Aperiodic (q '' T) := by
  intro h hh
  obtain ⟨t₀, ht₀⟩ := hne
  have htranslate : q t₀ + h ∈ q '' T := (mem_periods.mp hh (q t₀)).mpr ⟨t₀, ht₀, rfl⟩
  obtain ⟨t, ht, he⟩ := htranslate
  have hdiff : q (t - t₀) = h := by rw [map_sub, he]; abel
  have hclosed (s : G) (hs : s ∈ T) : s + (t - t₀) ∈ T := by
    have hm : q (s + (t - t₀)) ∈ q '' T := by
      rw [map_add, hdiff]
      exact (mem_periods.mp hh (q s)).mpr ⟨s, hs, rfl⟩
    obtain ⟨s', hs', he'⟩ := hm
    have heq := hq (Or.inl hs') (Or.inr ⟨s, hs, t, ht, t₀, ht₀, rfl⟩) he'
    exact heq ▸ hs'
  rw [← hdiff, ha _ (mem_periods_of_translate_subset hT hclosed), map_zero]

end Journal.Weights

#print axioms Journal.Weights.finite_periods
#print axioms Journal.Weights.aperiodic_image_periodQuotient
#print axioms Journal.Weights.ncard_eq_card_periods_mul
#print axioms Journal.Weights.aperiodic_image_of_injOn_periodTestSet
