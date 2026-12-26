import Extension.ExampleCost

/-! Exact quotient gains for the four-cycle example. -/

open Set
open scoped Matroid

namespace SS3.ExampleCost

private def cycle : Set (Fin 5) := {e | e ≠ 4}

private theorem cycle_eq : cycle = (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
  ext e
  change e ≠ 4 ↔ e ∈ ({0, 1, 2, 3} : Finset (Fin 5))
  fin_cases e <;> decide

private theorem cycle_ncard : cycle.ncard = 4 := by rw [cycle_eq, ncard_coe_finset]; decide

private theorem cost_eq_one : {e : Fin 5 | cost e = 1} = cycle := by
  ext e
  by_cases h : e = 4 <;> simp [cycle, cost, h]

private theorem cost_lt_two : {e : Fin 5 | cost e < 2} = cycle := by
  ext e
  by_cases h : e = 4 <;> simp [cycle, cost, h]

private theorem cycle_connected : IncidenceConnected tail head cycle := by
  apply (omittedTree_connected 0).mono
  rw [cycle_eq]
  exact fun _ he => Finset.mem_of_mem_erase he

private theorem cost_values_eq : costValues (graphicMatroid tail head) cost = {1, 2} := by
  ext t
  simp only [mem_costValues, graphicMatroid_ground, mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨e, rfl⟩
    by_cases h : e = 4 <;> simp [cost, h]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩

private noncomputable def cheapLayer := costLayerMinor (graphicMatroid tail head) cost 1

private theorem cheapLayer_eq : cheapLayer = (graphicMatroid tail head) ↾ cycle := by
  have hP : costStrictPrefix (graphicMatroid tail head) cost 1 = ∅ := by
    ext e
    by_cases h : e = 4 <;> simp [costStrictPrefix, cost, h]
  rw [cheapLayer, costLayerMinor_eq_restrict, hP, Matroid.contract_empty]
  simp [cost_eq_one]

private theorem omittedTree_isBase_cheapLayer (i : Fin 4) : cheapLayer.IsBase (omittedTree i : Set (Fin 5)) := by
  have hB := (isSpanningTree_iff_graphicMatroid_isBase full_connected (omittedTree i)).1 (omittedTree_minCost i).1
  have hsub : (omittedTree i : Set (Fin 5)) ⊆ cycle := by
    rw [cycle_eq]
    exact fun _ he => Finset.mem_of_mem_erase he
  rw [cheapLayer_eq]
  exact (hB.isBasis_ground.isBasis_subset hsub (by simp)).isBase_restrict

private theorem cheapLayer_rk_of_proper {X : Set (Fin 5)} (hX : X ⊂ cycle) : rk cheapLayer X = X.ncard := by
  obtain ⟨e, he, heX⟩ := Set.exists_of_ssubset hX
  have he4 : e.val < 4 := by
    have hne : e.val ≠ 4 := fun h => (show e ≠ 4 from he) (Fin.ext h)
    exact lt_of_le_of_ne (Nat.le_of_lt_succ e.isLt) hne
  let i : Fin 4 := ⟨e.val, he4⟩
  have hi : i.castSucc = e := Fin.ext rfl
  have hsub : X ⊆ (omittedTree i : Set (Fin 5)) := by
    intro j hj
    change j ∈ omittedTree i
    refine Finset.mem_erase.2 ⟨fun h => heX (by rwa [← hi, ← h]), ?_⟩
    have hm := hX.subset hj
    rwa [cycle_eq] at hm
  rw [rk, ((omittedTree_isBase_cheapLayer i).indep.subset hsub).eRk_eq_encard, ← ncard_def]

private theorem cheapLayer_rank : rank cheapLayer = 3 := by
  rw [rank, ← (omittedTree_isBase_cheapLayer 0).encard_eq_eRank, ← ncard_def, ncard_coe_finset,
    omittedTree_card]

private theorem expensiveLayer_rk (X : Set (Fin 5)) :
    rk (costLayerMinor (graphicMatroid tail head) cost 2) X = 0 := by
  rw [graphic_costLayerMinor_rk]
  rw [cost_lt_two, (incidenceConnected_iff_componentCount_eq_one tail head _).1 cycle_connected,
    (incidenceConnected_iff_componentCount_eq_one tail head _).1 (cycle_connected.mono subset_union_right)]

private theorem expensiveLayer_quotientSpread (diagonal : ZMod 4) (L : AddSubgroup (ZMod 4)) :
    quotientSpread (costLayerMinor (graphicMatroid tail head) cost 2) (fun e => {weight diagonal e}) L = 0 := by
  have hr : rank (costLayerMinor (graphicMatroid tail head) cost 2) = 0 := by
    simpa only [rk, rank, Matroid.eRk_univ_eq] using expensiveLayer_rk univ
  simp [quotientSpread, spread, upperExcess, lowerExcess, mass, hr, expensiveLayer_rk]

private theorem cheapLayer_quotientSpread (diagonal : ZMod 4) (L : AddSubgroup (ZMod 4)) (hL : L ≠ ⊤) :
    quotientSpread cheapLayer (fun e => {weight diagonal e}) L = Nat.card (ZMod 4 ⧸ L) - 1 := by
  classical
  let Q := ZMod 4 ⧸ L
  let := Fintype.ofFinite Q
  let f (e : Fin 5) : Q := QuotientAddGroup.mk' L (weight diagonal e)
  let W : Fin 5 → Set Q := fun e => {f e}
  let F (g : Q) : Set (Fin 5) := {e ∈ cycle | f e = g}
  have hq : 1 < Nat.card Q := L.one_lt_index_of_ne_top hL
  have : Nontrivial Q := not_subsingleton_iff_nontrivial.1 (fun h =>
    (not_le_of_gt hq) (Finite.card_le_one_iff_subsingleton.2 h))
  have hsurj (g : Q) : (F g).Nonempty := by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective L g
    let e : Fin 5 := ⟨z.val, z.val_lt.trans (by decide)⟩
    have h4 : e ≠ 4 := fun h => (show ¬ z.val = 4 from z.val_lt.ne) (congrArg Fin.val h)
    exact ⟨e, h4, by simp [f, weight, h4, e]⟩
  have hfsub (g : Q) : F g ⊆ cycle := fun _ he => he.1
  have hfproper (g : Q) : F g ⊂ cycle := by
    refine (hfsub g).ssubset_of_ne ?_
    obtain ⟨h, hh⟩ := exists_ne g
    obtain ⟨e, he, hf⟩ := hsurj h
    exact fun heq => hh (hf.symm.trans ((heq.symm.subset he : e ∈ F g).2))
  have hcompl (g : Q) : cycle \ F g ⊂ cycle := by
    refine sdiff_subset.ssubset_of_ne ?_
    obtain ⟨e, he⟩ := hsurj g
    exact fun heq => (heq.symm.subset he.1).2 he
  have hcover (g : Q) : (cycle \ F g).ncard + (F g).ncard = 4 :=
    (ncard_sdiff_add_ncard_of_subset (hfsub g) (Set.toFinite cycle)).trans cycle_ncard
  have hground : cheapLayer.E = cycle := by rw [cheapLayer_eq, Matroid.restrict_ground_eq]
  have hF (g : Q) : fibre W g ∩ cheapLayer.E = F g := by
    ext e
    simp [fibre, W, hground, F, eq_comm, and_comm]
  have hC (g : Q) : {e | ∃ h ∈ W e, h ≠ g} ∩ cheapLayer.E = cycle \ F g := by
    ext e
    by_cases he : e ∈ cycle <;> simp [W, hground, F, he]
  have hsum : ∑ g : Q, (F g).ncard = 4 := by
    let A : Finset (Fin 5) := {0, 1, 2, 3}
    have hfilter (g : Q) : ((A.filter (fun e => f e = g) : Finset (Fin 5)) : Set (Fin 5)) = F g := by
      rw [Finset.coe_filter]
      exact congrArg (fun X : Set (Fin 5) => {e ∈ X | f e = g}) cycle_eq.symm
    have ha := Finset.card_eq_sum_card_fiberwise (f := f) (s := A) (t := Finset.univ) (fun _ _ => by simp)
    calc
      (∑ g : Q, (F g).ncard) = ∑ g : Q, (A.filter (fun e => f e = g)).card :=
        Finset.sum_congr rfl fun g _ => by rw [← hfilter, ncard_coe_finset]
      _ = A.card := ha.symm
      _ = 4 := by decide
  have hmass : mass cheapLayer W = 4 := by
    rw [mass, finsum_eq_sum_of_fintype, ← hsum]
    apply Finset.sum_congr rfl
    intro g _
    calc
      rk cheapLayer (fibre W g) = rk cheapLayer (fibre W g ∩ cheapLayer.E) := by
        rw [rk, rk, Matroid.eRk_inter_ground]
      _ = (F g).ncard := by rw [hF, cheapLayer_rk_of_proper (hfproper g)]
  have hmandatory (g : Q) : mandatory cheapLayer W g + 1 = (F g).ncard := by
    have hr : rk cheapLayer {e | ∃ h ∈ W e, h ≠ g} = (cycle \ F g).ncard := by
      rw [rk, ← Matroid.eRk_inter_ground, hC, ← rk, cheapLayer_rk_of_proper (hcompl g)]
    have hh := hcover g
    have hp := (Set.ncard_pos (Set.toFinite (F g))).2 (hsurj g)
    rw [mandatory, cheapLayer_rank, hr]
    omega
  have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset Q)) rfl (fun g _ => hmandatory g)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, hsum] at htot
  have hcount : (∑ g : Q, mandatory cheapLayer W g) + Nat.card Q = 4 := htot
  have hlower : lowerExcess cheapLayer W = Nat.card Q - 1 := by
    rw [lowerExcess, cheapLayer_rank, finsum_eq_sum_of_fintype]
    change 3 - (∑ g : Q, mandatory cheapLayer W g) = Nat.card Q - 1
    omega
  have hW : project (QuotientAddGroup.mk' L) (fun e => {weight diagonal e}) = W := by
    funext e
    exact image_singleton
  rw [quotientSpread, hW, spread, upperExcess, hmass, cheapLayer_rank, hlower, max_eq_right]
  omega

/-- The threshold is tight on every proper quotient. -/
theorem costGain_eq_quotient_card_sub_one (diagonal : ZMod 4) (L : AddSubgroup (ZMod 4)) (hL : L ≠ ⊤) :
    costGain (graphicMatroid tail head) cost (fun e => {weight diagonal e}) L = Nat.card (ZMod 4 ⧸ L) - 1 := by
  classical
  rw [costGain, cost_values_eq, Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)),
    Finset.sum_singleton, expensiveLayer_quotientSpread, add_zero]
  exact cheapLayer_quotientSpread diagonal L hL

theorem quotient_threshold (diagonal : ZMod 4) (L : AddSubgroup (ZMod 4)) (hL : L ≠ ⊤) :
    Nat.card (ZMod 4 ⧸ L) = 1 + costGain (graphicMatroid tail head) cost (fun e => {weight diagonal e}) L := by
  rw [costGain_eq_quotient_card_sub_one diagonal L hL]
  have hp : 1 < L.index := L.one_lt_index_of_ne_top hL
  change 1 < Nat.card (ZMod 4 ⧸ L) at hp
  omega

theorem costGain_bot (diagonal : ZMod 4) :
    costGain (graphicMatroid tail head) cost (fun e => {weight diagonal e}) (⊥ : AddSubgroup (ZMod 4)) = 3 := by
  have hb : (⊥ : AddSubgroup (ZMod 4)) ≠ ⊤ := by
    intro h
    have hm : (1 : ZMod 4) ∈ (⊥ : AddSubgroup (ZMod 4)) := h.symm ▸ AddSubgroup.mem_top 1
    exact (by decide : (1 : ZMod 4) ≠ 0) (AddSubgroup.mem_bot.1 hm)
  rw [costGain_eq_quotient_card_sub_one diagonal _ hb]
  have h := (⊥ : AddSubgroup (ZMod 4)).card_eq_card_quotient_mul_card_addSubgroup
  rw [show Nat.card (ZMod 4) = 4 by rw [Nat.card_eq_fintype_card, ZMod.card], AddSubgroup.card_bot, mul_one] at h
  omega

theorem costGain_order_two (diagonal : ZMod 4) (L : AddSubgroup (ZMod 4)) (hcard : Nat.card L = 2) :
    costGain (graphicMatroid tail head) cost (fun e => {weight diagonal e}) L = 1 := by
  have hG : Nat.card (ZMod 4) = 4 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hL : L ≠ ⊤ := by
    intro h
    simp [h] at hcard
  rw [costGain_eq_quotient_card_sub_one diagonal L hL]
  have h := L.card_eq_card_quotient_mul_card_addSubgroup
  rw [hG, hcard] at h
  omega

/-- The general minimum-cost coverage theorem also proves full coverage in this example. -/
theorem treeSums_eq_univ_via_threshold (diagonal : ZMod 4) :
    minCostTreeSums tail head cost (fun e => {weight diagonal e}) = univ :=
  minCostTreeSums_eq_univ_of_forall_proper full_connected cost _ (fun _ => singleton_nonempty _)
    (fun L hL => (quotient_threshold diagonal L hL).le)

end SS3.ExampleCost
