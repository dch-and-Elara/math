import Design.Template
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators

namespace Journal.Forests

open LabelledGraph

open scoped Classical in
private theorem allocate {A B : Type} [Fintype A] [Fintype B] (quota : B → ℕ)
    (hq : ∑ b, quota b = Fintype.card A) :
    ∃ f : A → B, ∀ b, ∑ a, (if f a = b then 1 else 0 : ℕ) = quota b := by
  classical
  let e : A ≃ (b : B) × Fin (quota b) := Fintype.equivOfCardEq (by simpa using hq.symm)
  refine ⟨fun a => (e a).1, fun b => ?_⟩
  rw [← e.symm.sum_comp (fun a : A => if (e a).1 = b then 1 else 0)]
  simp only [Equiv.apply_symm_apply, Fintype.sum_sigma]
  have hf (i : B) : (∑ _ : Fin (quota i), (if i = b then 1 else 0 : ℕ)) =
      if i = b then quota i else 0 := by
    by_cases h : i = b <;> simp [h]
  simp [hf]

/-- A star at a private vertex uses the two triangle edges incident to it. -/
private def ordinaryTriangle (c : Option (Fin 3)) (i : Fin 3) : Prop :=
  c = some (nextLeaf i) ∨ c = some (prevLeaf i)

private instance (c : Option (Fin 3)) (i : Fin 3) : Decidable (ordinaryTriangle c i) := by
  unfold ordinaryTriangle
  infer_instance

private def ordinaryIndex (c : Option (Fin 3)) (i : Fin 3) : Fin 2 :=
  if ordinaryTriangle c i then 0 else 1

private def vertexBit (v : Option (Fin 3)) : Nat :=
  match v with
  | none => 3
  | some i => i.val

private def cutBit (mask : Fin 16) (v : Option (Fin 3)) : Bool :=
  mask.val.testBit (vertexBit v)

private def OrdinaryCuts (G : LabelledGraph (Option (Fin 3)) (BlockLabel 2))
    (c : Option (Fin 3)) : Prop :=
  ∀ i : Fin 3, ∃ mask : Fin 16,
    cutBit mask (G.ends (i, ordinaryIndex c i)).1 = true ∧
    cutBit mask (G.ends (i, ordinaryIndex c i)).2 = false ∧
    ∀ j : Fin 3, j ≠ i →
      cutBit mask (G.ends (j, ordinaryIndex c j)).1 =
        cutBit mask (G.ends (j, ordinaryIndex c j)).2

private instance (G : LabelledGraph (Option (Fin 3)) (BlockLabel 2))
    (c : Option (Fin 3)) : Decidable (OrdinaryCuts G c) := by
  unfold OrdinaryCuts
  infer_instance

private theorem ordinary_cuts_g (c : Option (Fin 3)) : OrdinaryCuts (blockG 2) c := by
  cases c with
  | none => decide
  | some i => revert i; decide

private theorem ordinary_cuts_h (c : Option (Fin 3)) : OrdinaryCuts (blockH 2) c := by
  cases c with
  | none => decide
  | some i => revert i; decide

private theorem forest_of_ordinary_cuts {G : LabelledGraph (Option (Fin 3)) (BlockLabel 2)}
    {c : Option (Fin 3)} (h : OrdinaryCuts G c) :
    G.Forest (fun e => ordinaryIndex c e.1 = e.2) := by
  apply forest_iff_cuts.mpr
  rintro ⟨i, j⟩ he
  change ordinaryIndex c i = j at he
  subst j
  obtain ⟨mask, hl, hr, hc⟩ := h i
  refine ⟨fun v => cutBit mask v = true, hl, by simp [hr], ?_⟩
  rintro ⟨i', j'⟩ he' hne
  change ordinaryIndex c i' = j' at he'
  subst j'
  have hi : i' ≠ i := fun he => hne (by subst i'; rfl)
  change (cutBit mask (G.ends (i', ordinaryIndex c i')).1 = true) ↔
    (cutBit mask (G.ends (i', ordinaryIndex c i')).2 = true)
  rw [hc i' hi]

private def ordinaryTag {k : Nat} (e : BlockLabel k) : BlockLabel 2 :=
  (e.1, if e.2.val = 0 then 0 else 1)

private theorem ordinary_star {k : Nat} (c : Option (Fin 3)) (pick : Fin 3 → Fin k)
    (hp : ∀ i, (pick i).val = 0 ↔ ordinaryTriangle c i) :
    (blockG k).CommonForest (blockH k) (fun e => pick e.1 = e.2) := by
  have hinj (e f : BlockLabel k) (he : pick e.1 = e.2) (hf : pick f.1 = f.2)
      (h : ordinaryTag e = ordinaryTag f) : e = f := by
    have hi : e.1 = f.1 := congrArg (fun e : BlockLabel 2 => e.1) h
    exact Prod.ext hi (he.symm.trans ((congrArg pick hi).trans hf))
  have hsub (e : BlockLabel k) (he : pick e.1 = e.2) :
      ordinaryIndex c (ordinaryTag e).1 = (ordinaryTag e).2 := by
    have hh : e.2.val = 0 ↔ ordinaryTriangle c e.1 := by rw [← he, hp]
    simp [ordinaryIndex, ordinaryTag, hh]
  constructor
  · refine forest_of_map id ordinaryTag hinj ?_ hsub
      (forest_of_ordinary_cuts (ordinary_cuts_g c))
    intro e
    by_cases h : e.2.val = 0 <;> simp [ordinaryTag, blockG, h]
  · exact forest_of_map id ordinaryTag hinj (fun _ => rfl) hsub
      (forest_of_ordinary_cuts (ordinary_cuts_h c))

private theorem fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

open scoped Classical

/-- Assign all ordinary star uses, with exactly the given marginal count of every label. -/
theorem ordinary_assignment {T : Type} [Fintype T] {k : ℕ} (hk : 2 ≤ k)
    (m : Fin 3 → Fin k → ℕ) (hs : ∀ i, ∑ j, m i j = Fintype.card T)
    (h01 : m 0 ⟨0, by omega⟩ + m 1 ⟨0, by omega⟩ ≥ m 2 ⟨0, by omega⟩)
    (h02 : m 0 ⟨0, by omega⟩ + m 2 ⟨0, by omega⟩ ≥ m 1 ⟨0, by omega⟩)
    (h12 : m 1 ⟨0, by omega⟩ + m 2 ⟨0, by omega⟩ ≥ m 0 ⟨0, by omega⟩)
    (hub : m 0 ⟨0, by omega⟩ + m 1 ⟨0, by omega⟩ + m 2 ⟨0, by omega⟩ ≤ 2 * Fintype.card T)
    (heven : Even (m 0 ⟨0, by omega⟩ + m 1 ⟨0, by omega⟩ + m 2 ⟨0, by omega⟩)) :
    ∃ s : T → BlockLabel k → Prop,
      (∀ x, (blockG k).CommonForest (blockH k) (s x)) ∧
        ∀ (i : Fin 3) (j : Fin k), ∑ x : T, (if s x (i, j) then 1 else 0 : ℕ) = m i j := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  let a (i : Fin 3) := m i z
  change a 0 + a 1 ≥ a 2 at h01
  change a 0 + a 2 ≥ a 1 at h02
  change a 1 + a 2 ≥ a 0 at h12
  change a 0 + a 1 + a 2 ≤ 2 * Fintype.card T at hub
  change Even (a 0 + a 1 + a 2) at heven
  obtain ⟨q, hq⟩ := heven
  let centreQuota : Option (Fin 3) → ℕ
    | none => Fintype.card T - q
    | some i => q - a i
  have hcentre : ∑ c, centreQuota c = Fintype.card T := by
    rw [Fintype.sum_option, Fin.sum_univ_three]
    change Fintype.card T - q + (q - a 0 + (q - a 1) + (q - a 2)) = _
    omega
  have hpairs (i : Fin 3) : centreQuota (some (nextLeaf i)) +
      centreQuota (some (prevLeaf i)) = a i := by
    rcases fin3_cases i with rfl | rfl | rfl
    · change q - a 1 + (q - a 2) = a 0
      omega
    · change q - a 2 + (q - a 0) = a 1
      omega
    · change q - a 0 + (q - a 1) = a 2
      omega
  obtain ⟨centre, hcentres⟩ := allocate (A := T) centreQuota hcentre
  let tri (i : Fin 3) (x : T) := ordinaryTriangle (centre x) i
  have htri (i : Fin 3) : ∑ x, (if tri i x then 1 else 0 : ℕ) = m i z := by
    rw [← show a i = m i z from rfl, ← hpairs i, ← hcentres (some (nextLeaf i)),
      ← hcentres (some (prevLeaf i)),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hl : centre x = some (nextLeaf i)
    · simp [tri, ordinaryTriangle, hl, triangle_distinct i]
    · by_cases hr : centre x = some (prevLeaf i)
      · simp [tri, ordinaryTriangle, hr, Ne.symm (triangle_distinct i)]
      · simp [tri, ordinaryTriangle, hl, hr]
  let available (i : Fin 3) := {x : T // ¬tri i x}
  let spokeQuota (i : Fin 3) (j : Fin k) := if j = z then 0 else m i j
  have hspoke (i : Fin 3) : ∑ j, spokeQuota i j = Fintype.card (available i) := by
    have hsplit : (∑ j, spokeQuota i j) + m i z = Fintype.card T := by
      rw [← hs i, ← show (∑ j : Fin k, if j = z then m i z else 0) = m i z by simp,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = z <;> simp [spokeQuota, h]
    have hcard : Fintype.card {x // tri i x} = m i z := by
      rw [Fintype.card_subtype, Finset.card_filter]
      exact htri i
    have hc : Fintype.card (available i) = Fintype.card T - m i z := by
      simp only [available, Fintype.card_subtype_compl, hcard]
    omega
  obtain ⟨spoke, hspokes⟩ := Classical.axiomOfChoice (fun i =>
    allocate (A := available i) (spokeQuota i) (hspoke i))
  have hnonzero (i : Fin 3) (x : available i) : spoke i x ≠ z := by
    intro h
    have hz := hspokes i z
    simp only [spokeQuota, ite_eq_left rfl] at hz
    have hzero : (∑ x : available i, (if spoke i x = z then 1 else 0 : ℕ)) = 0 := by
      refine Eq.trans ?_ hz
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : spoke i y = z <;> simp [hy]
    have hle := Finset.single_le_sum
      (f := fun x : available i => if spoke i x = z then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    have hterm : (if spoke i x = z then 1 else 0 : ℕ) = 1 := by simp [h]
    rw [hterm, hzero] at hle
    omega
  let pick (x : T) (i : Fin 3) : Fin k := if h : tri i x then z else spoke i ⟨x, h⟩
  have hpick (x : T) (i : Fin 3) : pick x i = z ↔ tri i x := by
    by_cases h : tri i x
    · simp [pick, h]
    · simp [pick, h, hnonzero i ⟨x, h⟩]
  refine ⟨fun x e => pick x e.1 = e.2, ?_, ?_⟩
  · intro x
    apply ordinary_star (centre x) (pick x)
    intro i
    change (pick x i).val = z.val ↔ tri i x
    rw [← Fin.ext_iff]
    exact hpick x i
  · intro i j
    by_cases hj : j = z
    · subst j
      simpa only [hpick] using htri i
    · have hsum : (∑ x : available i, (if pick x.val i = j then 1 else 0 : ℕ)) = m i j := by
        rw [← show spokeQuota i j = m i j by simp [spokeQuota, hj], ← hspokes i j]
        apply Finset.sum_congr rfl
        intro x _
        have hx : ¬tri i x.val := x.property
        simp [pick, hx]
      calc
        _ = ∑ x, (if pick x i = j then 1 else 0 : ℕ) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : pick x i = j <;> simp [h]
        _ = ∑ x ∈ Finset.univ.filter (fun x => ¬tri i x),
            (if pick x i = j then 1 else 0 : ℕ) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro x _ hx
          have ht : tri i x := by simpa using hx
          simp [pick, ht, Ne.symm hj]
        _ = _ := (Finset.sum_subtype _ (by intro x; simp) _).trans hsum

#print axioms Journal.Forests.ordinary_assignment

end Journal.Forests
