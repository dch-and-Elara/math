import Extension.Tame
import Mathlib.Data.ZMod.Basic

open Set Journal.Weights
open scoped Pointwise
namespace SS3.ExampleTame

abbrev A := ZMod 2 × ZMod 5
def pair (x : ZMod 2) : Set A := {(x,0), (x,1)}
def total : Set A := {(1,0), (1,1), (1,2)}

theorem internal (x : ZMod 2) : NoNTorsion 2 (differenceGroup (pair x)) := by
  have h : differenceGroup (pair x) ≤ (AddMonoidHom.fst (ZMod 2) (ZMod 5)).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    have hfst (v : A) (hv : v ∈ pair x) : v.1 = x := by
      simp only [pair, mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl|rfl <;> rfl
    change a.1 - b.1 = 0
    rw [hfst _ ha,hfst _ hb,sub_self]
  intro g hg
  have h0 : (g : A).1 = 0 := h g.property
  have h1 : (2 : ℕ) • (g : A).2 = 0 :=
    congrArg (fun z : differenceGroup (pair x) => (z : A).2) hg
  have hinj : ∀ z : ZMod 5, (2 : ℕ) • z = 0 → z = 0 := by decide
  exact Subtype.ext (Prod.ext h0 (hinj _ h1))

theorem global_failure : ¬ NoNTorsion 2 (differenceGroup (pair 0 ∪ pair 1)) := by
  have hg : ((1,0) : A) ∈ differenceGroup (pair 0 ∪ pair 1) := by
    apply AddSubgroup.subset_closure
    exact ⟨(1,0),Or.inr (mem_insert _ _),(0,0),Or.inl (mem_insert _ _),by decide⟩
  intro h
  have h0 := h ⟨(1,0),hg⟩ (Subtype.ext (show (2 : ℕ) • ((1,0) : A) = 0 by decide))
  exact (show ((1,0) : A) ≠ 0 by decide) (congrArg Subtype.val h0)

theorem pair_sum : pair 0 + pair 1 = total := by
  ext z
  rw [mem_add]
  simp only [pair, total, mem_insert_iff, mem_singleton_iff, or_and_right, exists_or,
    exists_eq_left, and_or_left]
  simp [Prod.mk_add_mk, or_assoc, eq_comm,one_add_one_eq_two]

theorem total_size : total.ncard = 3 := by
  have h : total = (↑({(1,0),(1,1),(1,2)} : Finset A) : Set A) := by
    ext z
    simp [total]
  rw [h,ncard_coe_finset]
  decide

theorem total_aperiodic : periods total = ⊥ := by
  apply bot_unique
  intro g hg
  have h0 := (hg (1,0)).mpr (show ((1,0) : A) ∈ total by simp [total])
  have h1 := (hg (1,1)).mpr (show ((1,1) : A) ∈ total by simp [total])
  have h2 := (hg (1,2)).mpr (show ((1,2) : A) ∈ total by simp [total])
  suffices ht : ∀ z : A, (1,0) + z ∈ total → (1,1) + z ∈ total → (1,2) + z ∈ total → z = 0 from
    show g = 0 from ht g h0 h1 h2
  simp only [total, mem_insert_iff, mem_singleton_iff]
  decide

end SS3.ExampleTame
