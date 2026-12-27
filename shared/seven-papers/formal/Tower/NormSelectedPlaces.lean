import Tower.NormProfile

open NumberField
namespace Seven.Tower.Norm
open Primes
noncomputable section
attribute [local instance] Primes.Data.normNumberField

namespace Step
variable {D : Data} {n : ℕ} {V A B U : Type} [Fintype V]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup U] (S : Step D n V A B U)

def finitePlace {p : ℕ} (hp : p.Prime) (w : D.Places n p) : FinitePlace (D.K n) :=
  FinitePlace.mk ⟨w.val,w.property.1,
    Ideal.ne_bot_of_liesOver_of_ne_bot (show Data.primeZ p ≠ ⊥ by simp [Data.primeZ,hp.ne_zero]) _⟩

theorem finitePlace_ideal {p : ℕ} (hp : p.Prime) (w : D.Places n p) :
    (finitePlace hp w).maximalIdeal.asIdeal = w.val := by
  simp [finitePlace,FinitePlace.maximalIdeal_mk]

theorem over_unique {v : V} {p q : ℕ} (h : S.over v p) (h' : S.over v q) : p = q := by
  cases e : S.support.label v with
  | inl w =>
    have hp : p = 0 := by simpa [over,e] using h
    have hq : q = 0 := by simpa [over,e] using h'
    exact hp.trans hq.symm
  | inr w =>
    have hw : w.val.maximalIdeal.asIdeal.LiesOver (Data.primeZ p) := by simpa [over,e] using h
    have hw' : w.val.maximalIdeal.asIdeal.LiesOver (Data.primeZ q) := by simpa [over,e] using h'
    simpa only [Int.natAbs_natCast] using Int.associated_iff_natAbs.mp
      (Ideal.span_singleton_eq_span_singleton.mp (hw.over.trans hw'.over.symm))

def primeSlot {p : ℕ} (hp : p.Prime) (all : ∀ w, finitePlace hp w ∈ S.support.finite)
    (w : D.Places n p) : V := S.support.label.symm (.inr ⟨finitePlace hp w,all w⟩)

theorem primeSlot_ideal {p : ℕ} (hp : p.Prime) (all) (w : D.Places n p) :
    S.atIdeal (S.primeSlot hp all w) w.val := by
  simp [atIdeal,primeSlot,finitePlace_ideal]

theorem primeSlot_over {p : ℕ} (hp : p.Prime) (all) (w : D.Places n p) :
    S.over (S.primeSlot hp all w) p := by
  simpa [over,primeSlot,finitePlace_ideal] using w.property.2

theorem primeSlot_inj {p : ℕ} (hp : p.Prime) (all) : Function.Injective (S.primeSlot hp all) := by
  intro a b h
  have ha := S.primeSlot_ideal hp all a
  rw [h] at ha
  simp [atIdeal,primeSlot,finitePlace_ideal] at ha
  exact Subtype.ext ha.symm

theorem over_primeSlot {p : ℕ} (hp : p.Prime) (all) {v : V} (h : S.over v p) :
    ∃ w, S.primeSlot hp all w = v := by
  cases he : S.support.label v with
  | inl u => exact (hp.ne_zero (by simpa [over,he] using h)).elim
  | inr u =>
    have hu : u.val.maximalIdeal.asIdeal.LiesOver (Data.primeZ p) := by
      simpa [over,he] using h
    let w : D.Places n p := ⟨_,u.val.maximalIdeal.isPrime,hu⟩
    refine ⟨w,S.support.label.injective ?_⟩
    rw [he]
    simp only [primeSlot,Equiv.apply_symm_apply,Sum.inr.injEq]
    apply Subtype.ext
    change FinitePlace.mk u.val.maximalIdeal = u.val
    exact FinitePlace.mk_maximalIdeal _

def twoPrimes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (left : ∀ w, finitePlace hp w ∈ S.support.finite)
    (right : ∀ w, finitePlace hq w ∈ S.support.finite) :
    (D.Places n p ⊕ D.Places n q) ↪ V where
  toFun := Sum.elim (S.primeSlot hp left) (S.primeSlot hq right)
  inj' := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (S.primeSlot_inj hp left e)
    · change S.primeSlot hp left a = S.primeSlot hq right b at e
      exact (ne (S.over_unique (e ▸ S.primeSlot_over hp left a)
        (S.primeSlot_over hq right b))).elim
    · change S.primeSlot hq right a = S.primeSlot hp left b at e
      exact (ne (S.over_unique (S.primeSlot_over hp left b)
        (e ▸ S.primeSlot_over hq right a))).elim
    · exact congrArg Sum.inr (S.primeSlot_inj hq right e)

theorem twoPrimes_covers {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (left right) (outside : ∀ v, ¬ S.over v p → ¬ S.over v q → S.negligible v) :
    S.covers (S.twoPrimes hp hq ne left right) := by
  intro v hv
  apply outside v
  · intro h
    obtain ⟨w,hw⟩ := S.over_primeSlot hp left h
    exact hv ⟨.inl w,hw⟩
  · intro h
    obtain ⟨w,hw⟩ := S.over_primeSlot hq right h
    exact hv ⟨.inr w,hw⟩

end Step

namespace Step
variable {D : Data} {V A B U : Type} [Fintype V]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]

theorem second_of_places (S : Step D 1 V A B U)
    (left : ∀ w, finitePlace (show Nat.Prime 19 by decide) w ∈ S.support.finite)
    (right : ∀ w, finitePlace (show Nat.Prime 85121 by norm_num) w ∈ S.support.finite)
    (outside : ∀ v, ¬ S.over v 19 → ¬ S.over v 85121 → S.negligible v)
    (atLeft : ∀ v, S.over v 19 → (S.places v).Tested (bRam false))
    (atRight : ∀ v, S.over v 85121 → (S.places v).Tested (bRam true)) : S.Second := by
  have hp : Nat.Prime 19 := by decide
  have hq : Nat.Prime 85121 := by norm_num
  refine ⟨S.twoPrimes hp hq (by decide) left right,
    S.twoPrimes_covers hp hq (by decide) left right outside,?_,?_⟩
  · exact fun w => ⟨S.primeSlot_ideal hp left w,atLeft _ (S.primeSlot_over hp left w)⟩
  · exact fun w => ⟨S.primeSlot_ideal hq right w,atRight _ (S.primeSlot_over hq right w)⟩

theorem higher_of_places (j : ℕ) (S : Step D (j+2) V A B U)
    (avoid : ¬ D.good 85121)
    (left : ∀ w, finitePlace (D.prP j) w ∈ S.support.finite)
    (right : ∀ w, finitePlace (D.prQ j) w ∈ S.support.finite)
    (outside : ∀ v, ¬ S.over v (D.P j) → ¬ S.over v (D.Q j) → (S.places v).Outside)
    (atLeft : ∀ v, S.over v (D.P j) → (S.places v).Good (D.P j) (D.residue (j+2) (D.P j)))
    (atRight : ∀ v, S.over v (D.Q j) → (S.places v).Good (D.Q j) (D.residue (j+2) (D.Q j))) :
    S.Higher j := by
  have hp := D.prP j
  have hq := D.prQ j
  have ne : D.P j ≠ D.Q j := (D.increasing (show 2*j < 2*j+1 by omega)).ne
  refine ⟨S.twoPrimes hp hq ne left right,
    S.twoPrimes_covers hp hq ne left right (fun v h h' => .inl (outside v h h')),?_,?_⟩
  · intro w
    refine ⟨S.primeSlot_ideal hp left w,fun _ => ?_⟩
    rw [(D.new_upper avoid j _ (.inl rfl)).1]
    exact atLeft _ (S.primeSlot_over hp left w)
  · intro w
    refine ⟨S.primeSlot_ideal hq right w,fun _ => ?_⟩
    rw [(D.new_upper avoid j _ (.inr rfl)).1]
    exact atRight _ (S.primeSlot_over hq right w)

def firstPrime (i : Fin 6) : ℕ := ![0,2,3,11,71,79] i

theorem firstPrime_isPrime {i : Fin 6} (h : i ≠ 0) : (firstPrime i).Prime := by
  fin_cases i <;> first | exact (h rfl).elim | decide +kernel

theorem first_unique (S : Step D 0 V A B U) (avoid : ¬ D.good 85121)
    (finite : ∀ (i) (h : i ≠ 0) w,
      finitePlace (firstPrime_isPrime h) w ∈ S.support.finite) :
    ∀ i, ∃! v, S.over v (firstPrime i) := by
  intro i
  by_cases h : i = 0
  · subst i
    have rank : Module.finrank ℚ (D.K 0) = 1 := by simpa using (D.tower avoid).2.1 0
    have card : Nat.card (InfinitePlace (D.K 0)) = 1 := by
      rw [Nat.card_eq_fintype_card,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one rank,
        InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one rank,add_zero]
    obtain ⟨u,hu⟩ := Nat.card_eq_one_iff_exists.mp card
    refine ⟨S.support.label.symm (.inl u),by simp [over,firstPrime],?_⟩
    intro v hv
    apply S.support.label.injective
    rw [Equiv.apply_symm_apply]
    cases e : S.support.label v with
    | inl w => exact congrArg Sum.inl (hu w)
    | inr w =>
      have hl : w.val.maximalIdeal.asIdeal.LiesOver (Data.primeZ 0) := by
        simpa [over,e,firstPrime] using hv
      have he : w.val.maximalIdeal.asIdeal.under ℤ = ⊥ := by simpa [Data.primeZ] using hl.over.symm
      exact (w.val.maximalIdeal.ne_bot (Ideal.eq_bot_of_under_eq_bot he)).elim
  · let hp := firstPrime_isPrime h
    obtain ⟨w,hw⟩ := Nat.card_eq_one_iff_exists.mp (D.rational_places avoid _ hp).1
    refine ⟨S.primeSlot hp (finite i h) w,S.primeSlot_over hp (finite i h) w,?_⟩
    intro v hv
    obtain ⟨w',e⟩ := S.over_primeSlot hp (finite i h) hv
    rw [← e,hw w']

theorem first_of_places (S : Step D 0 V A B U) (b : Bool)
    (unique : ∀ i, ∃! v, S.over v (firstPrime i))
    (outside : ∀ v, (∀ i, ¬ S.over v (firstPrime i)) → (S.places v).Outside)
    (atRow : ∀ i v, S.over v (firstPrime i) → (S.places v).Tested (aRow b i) ∨
      (![4,1,1,1,2,2] i = 1 ∧ (S.places v).Outside)) : S.First b := by
  choose slot hs hu using unique
  have ne : Function.Injective firstPrime := by decide +kernel
  have sep (i j) (h : slot i = slot j) : i = j := by
    exact ne (S.over_unique (h ▸ hs i) (hs j))
  refine ⟨⟨slot,sep⟩,?_,?_⟩
  · intro v hv
    exact .inl (outside v (fun i he => hv ⟨i,(hu i v he).symm⟩))
  · intro i
    refine ⟨hs i,?_⟩
    rw [a_table]
    exact atRow i _ (hs i)

end Step
end
#print axioms Step.first_of_places
#print axioms Step.second_of_places
#print axioms Step.higher_of_places
end Seven.Tower.Norm
