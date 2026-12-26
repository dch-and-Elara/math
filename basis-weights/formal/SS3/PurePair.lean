import SS3.MixedBase
import SS3.TypeIndicator
import SS3.CoreContribution

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [AddCommGroup G]

private theorem triple_base_distinct {M : Matroid E} {a b c : E}
    (hr : rank M = 3) (hB : M.IsBase ({a, b, c} : Set E)) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hcard : ({a, b, c} : Set E).encard = 3 :=
    hB.encard_eq_eRank.trans ((ENat.toNat_eq_iff (by decide : (3 : ℕ) ≠ 0)).1 hr)
  have hpair (u v : E) : ({u, v} : Set E).encard ≠ 3 := by
    by_cases h : u = v
    · simp [h]
    · simp [Set.encard_pair h]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst b
    exact hpair a c (by simpa using hcard)
  · intro h
    subst c
    rw [Set.insert_comm a b] at hcard
    exact hpair b a (by simpa using hcard)
  · intro h
    subst c
    exact hpair a b (by simpa using hcard)

private theorem triple_base_weights {M : Matroid E} {W : E → Set G} {a b c : E}
    (hr : rank M = 3) (hB : M.IsBase ({a, b, c} : Set E))
    {x y z : G} (hx : x ∈ W a) (hy : y ∈ W b) (hz : z ∈ W c) :
    ∃ B : Finset E, (B : Set E) = {a, b, c} ∧
      ∃ f : E → G, (∀ i ∈ B, f i ∈ W i) ∧ (∑ i ∈ B, f i) = x + y + z := by
  classical
  obtain ⟨hab, hac, hbc⟩ := triple_base_distinct hr hB
  let f (i : E) := if i = a then x else if i = b then y else z
  refine ⟨{a, b, c}, by simp, f, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simpa [f] using hx
    · simpa [f, hab.symm] using hy
    · simpa [f, hac.symm, hbc.symm] using hz
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    simp [f, hab.symm, hac.symm, hbc.symm, add_assoc]

theorem triple_base_sum_mem_sums {M : Matroid E} {W : E → Set G} {a b c : E}
    (hr : rank M = 3) (hB : M.IsBase ({a, b, c} : Set E))
    {x y z : G} (hx : x ∈ W a) (hy : y ∈ W b) (hz : z ∈ W c) :
    x + y + z ∈ sums M W := by
  obtain ⟨B, hcoe, f, hf, hsum⟩ := triple_base_weights hr hB hx hy hz
  exact ⟨B, hcoe.symm ▸ hB, f, hf, hsum⟩

theorem triple_base_sum_mem_core_of_le {M : Matroid E} {W : E → Set G} {a b c : E}
    (hr : rank M = 3) (hB : M.IsBase ({a, b, c} : Set E))
    {x y z : G} (hx : x ∈ W a) (hy : y ∈ W b) (hz : z ∈ W c)
    {i j : E} (hi : i ∈ ({a, b, c} : Set E)) (hj : j ∈ ({a, b, c} : Set E))
    {L : AddSubgroup G} (hL : L ≤ periods (W i) ⊔ periods (W j)) :
    x + y + z ∈ core L (sums M W) := by
  obtain ⟨B, hcoe, f, hf, hsum⟩ := triple_base_weights hr hB hx hy hz
  have hiB : i ∈ (B : Set E) := hcoe.symm ▸ hi
  have hjB : j ∈ (B : Set E) := hcoe.symm ▸ hj
  exact hsum ▸ base_period_core_of_le (hcoe.symm ▸ hB) hf hiB hjB le_rfl le_rfl hL

variable [Finite E] [Finite G]

theorem pure_pair {M : Matroid E} {W : E → Set G} (hb : Bad M W)
    {L P : AddSubgroup G} (hl : LeastLow M W L) (hp : Realized M W L P)
    {a b c : E} (hB : M.IsBase ({a, b, c} : Set E))
    {x y z : G} (hx : x ∈ W a) (hy : y ∈ W b) (hz : z ∈ W c)
    (hc : InType W L P c) (hn : x + y + z ∉ core L (sums M W)) :
    Pure M W L P x ∨ Pure M W L P y := by
  have hcNonloop : M.IsNonloop c := hB.indep.isNonloop_of_mem (by simp)
  have hmixed {d : E} (hd : M.IsNonloop d) (hnt : ¬ InType W L P d) :
      d ≠ c ∧ M.Indep ({d, c} : Set E) ∧ L ≤ periods (W d) ⊔ periods (W c) := by
    have hne : periods (W d) ≠ periods (W c) := by
      intro heq
      exact hnt ⟨heq.symm ▸ hc.1, heq.symm ▸ hc.2⟩
    obtain ⟨hdc, hind⟩ := ne_and_indep_pair_of_periods_ne hb.sat hd hcNonloop hne
    refine ⟨hdc, hind, ?_⟩
    by_cases hLd : L ≤ periods (W d)
    · exact hLd.trans le_sup_left
    · have hPd : ¬ P ≤ periods (W d) := fun h => hnt ⟨h, hLd⟩
      exact (hl.le_join hb hp.1 ⟨d, hd, rfl⟩ hPd).trans (sup_le (hc.1.trans le_sup_right) le_sup_left)
  have hwitness {t : G} (ht : ¬ Pure M W L P t) :
      ∃ s ∈ orbit L t, ∃ d, M.IsNonloop d ∧ s ∈ W d ∧ ¬ InType W L P d := by
    by_contra! h
    exact ht h
  have hout {s : G} (hdiff : s - (x + y + z) ∈ L) (hs : s ∈ core L (sums M W)) : False :=
    hn ((mem_periods.1 (le_periods_core L _ hdiff) (x + y + z)).1
      (by simpa only [add_sub_cancel] using hs))
  by_contra! h
  obtain ⟨x', hx', u, hu, hux, hunt⟩ := hwitness h.1
  obtain ⟨y', hy', v, hv, hvy, hvnt⟩ := hwitness h.2
  obtain ⟨huc, hiu, hujoin⟩ := hmixed hu hunt
  obtain ⟨hvc, hiv, hvjoin⟩ := hmixed hv hvnt
  obtain ⟨hab, hac, hbc⟩ := triple_base_distinct hb.rank_eq hB
  rcases mixed_base hB hab hac hbc hb.rank_eq hu hv huc hvc hiu hiv with hub | hav | huv
  · refine hout (s := x' + y + z) ?_ ?_
    · rw [show x' + y + z - (x + y + z) = x' - x by abel]
      exact mem_orbit.1 hx'
    · exact triple_base_sum_mem_core_of_le hb.rank_eq hub hux hy hz (i := u) (j := c)
        (by simp) (by simp) hujoin
  · refine hout (s := x + y' + z) ?_ ?_
    · rw [show x + y' + z - (x + y + z) = y' - y by abel]
      exact mem_orbit.1 hy'
    · exact triple_base_sum_mem_core_of_le hb.rank_eq hav hx hvy hz (i := v) (j := c)
        (by simp) (by simp) hvjoin
  · refine hout (s := x' + y' + z) ?_ ?_
    · rw [show x' + y' + z - (x + y + z) = (x' - x) + (y' - y) by abel]
      exact L.add_mem (mem_orbit.1 hx') (mem_orbit.1 hy')
    · exact triple_base_sum_mem_core_of_le hb.rank_eq huv hux hvy hz (i := u) (j := c)
        (by simp) (by simp) hujoin

end SS3
