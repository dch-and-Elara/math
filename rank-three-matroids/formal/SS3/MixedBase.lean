import SS3.Contract
import SS3.Flat

open Set Journal.Weights
open scoped Matroid

namespace SS3

variable {E G : Type*} [AddCommGroup G]

/-- In rank two, nonloops that fail to form a base generate the same closed singleton. -/
private theorem closure_singleton_eq_of_not_base_pair [Finite E] {N : Matroid E}
    (hr : N.eRank = 2) {x y : E} (hx : N.IsNonloop x) (hy : N.IsNonloop y)
    (hn : ¬ N.IsBase ({x, y} : Set E)) : N.closure {x} = N.closure {y} := by
  apply hx.closure_eq_of_mem_closure
  by_contra hout
  have hne : x ≠ y := by
    intro hxy
    subst y
    exact hout (N.mem_closure_of_mem' (Set.mem_singleton x) hx.mem_ground)
  have hind := hy.indep.insert_indep_iff.2 (Or.inl ⟨hx.mem_ground, hout⟩)
  apply hn (hind.isBase_of_eRk_ge (Set.toFinite _) ?_)
  rw [hr, hind.eRk_eq_encard, Set.encard_pair hne]

/-- After contracting `c`, the three failures would identify the closed singletons
of `a` and `b`, which form a base in the contraction. -/
theorem mixed_base [Finite E] {M : Matroid E} {a b c u v : E}
    (hB : M.IsBase ({a, b, c} : Set E)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : rank M = 3) (hu : M.IsNonloop u) (hv : M.IsNonloop v)
    (huc : u ≠ c) (hvc : v ≠ c) (hiu : M.Indep ({u, c} : Set E))
    (hiv : M.Indep ({v, c} : Set E)) :
    M.IsBase ({u, b, c} : Set E) ∨ M.IsBase ({a, v, c} : Set E) ∨
      M.IsBase ({u, v, c} : Set E) := by
  let N := M ／ ({c} : Set E)
  have hc : M.IsNonloop c := hB.indep.isNonloop_of_mem (by simp)
  have hpair {x y : E} (hxc : x ≠ c) (hyc : y ≠ c) :
      N.IsBase ({x, y} : Set E) ↔ M.IsBase ({x, y, c} : Set E) := by
    have heq : insert c ({x, y} : Set E) = {x, y, c} := by
      rw [Set.insert_comm c x, Set.pair_comm c y]
    simpa [heq, hxc.symm, hyc.symm] using
      contract_isBase_iff M c hc ({x, y} : Set E)
  have hbase : N.IsBase ({a, b} : Set E) := (hpair hac hbc).2 hB
  have haN := hbase.indep.isNonloop_of_mem (Set.mem_insert a {b})
  have hbN := hbase.indep.isNonloop_of_mem (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have hnonloop {x : E} (hx : M.IsNonloop x) (hxc : x ≠ c)
      (hi : M.Indep ({x, c} : Set E)) : N.IsNonloop x := by
    have hout := (hc.indep.insert_indep_iff_of_notMem (show x ∉ ({c} : Set E) by simpa)).1 hi
    exact Matroid.contract_isNonloop_iff.2 ⟨hx.mem_ground, hout.2⟩
  have huN := hnonloop hu huc hiu
  have hvN := hnonloop hv hvc hiv
  have hrN : N.eRank = 2 := by
    have h := rank_contract_add M c hc
    change rank N + 1 = rank M at h
    exact (ENat.toNat_eq_iff (by decide : (2 : ℕ) ≠ 0)).1 (show rank N = 2 by omega)
  by_contra! hn
  have hub : ¬ N.IsBase ({u, b} : Set E) := fun h => hn.1 ((hpair huc hbc).1 h)
  have hav : ¬ N.IsBase ({a, v} : Set E) := fun h => hn.2.1 ((hpair hac hvc).1 h)
  have huv : ¬ N.IsBase ({u, v} : Set E) := fun h => hn.2.2 ((hpair huc hvc).1 h)
  have hcl : N.closure {a} = N.closure {b} := by
    calc
      N.closure {a} = N.closure {v} := closure_singleton_eq_of_not_base_pair hrN haN hvN hav
      _ = N.closure {u} := (closure_singleton_eq_of_not_base_pair hrN huN hvN huv).symm
      _ = N.closure {b} := closure_singleton_eq_of_not_base_pair hrN huN hbN hub
  have ha_cl : a ∈ N.closure {b} := by
    rw [← hcl]
    exact N.mem_closure_of_mem' (Set.mem_singleton a) haN.mem_ground
  exact ((hbN.indep.insert_indep_iff_of_notMem (by simpa using hab)).1 hbase.indep).2 ha_cl

/-- Distinct local periods in a saturated weighting exclude equality and parallelism. -/
theorem ne_and_indep_pair_of_periods_ne {M : Matroid E} {W : E → Set G}
    (hs : Saturated M W) {u c : E} (hu : M.IsNonloop u) (hc : M.IsNonloop c)
    (hne : periods (W u) ≠ periods (W c)) : u ≠ c ∧ M.Indep ({u, c} : Set E) := by
  have hlist {a b : E} (hb : b ∈ M.E) (h : b ∈ M.closure {a}) : W a ⊆ W b := by
    intro g hg
    have hsub : ({a} : Set E) ⊆ fibre W g := Set.singleton_subset_iff.2 hg
    exact (saturated_closure M W hs b hb g).1 (M.closure_subset_closure hsub h)
  refine ⟨fun h => hne (congrArg (fun x => periods (W x)) h), ?_⟩
  have hout : u ∉ M.closure {c} := fun h =>
    hne (congrArg periods
      (Set.Subset.antisymm (hlist hc.mem_ground (hu.mem_closure_singleton h)) (hlist hu.mem_ground h)))
  exact hc.indep.insert_indep_iff.2 (Or.inl ⟨hu.mem_ground, hout⟩)

end SS3
