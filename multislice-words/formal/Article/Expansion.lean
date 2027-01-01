import Article.Kernel

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
variable {I M : Type} [AddCommGroup M]

theorem restricted (D : Finset (Finset I)) (z : Finset I) (h : Finset (Finset I) → M) :
    mob h (D.filter (hit z)) =
    ∑ T∈D.powerset, if (∀ A∈T, hit z A) then ((-1:ℤ)^T.card) • h T else 0 := by
  have e : (D.filter (hit z)).powerset =
      D.powerset.filter (fun T => ∀ A∈T, hit z A) := by
    ext T
    rw [mem_powerset,mem_filter,mem_powerset]
    exact ⟨fun s => ⟨s.trans (filter_subset _ _),fun A m => (mem_filter.mp (s m)).2⟩,
      fun u A m => mem_filter.mpr ⟨u.1 m,u.2 _ m⟩⟩
  rw [mob,e,Finset.sum_filter]

theorem combine_masks (K : Finset I) (D : Finset (Finset I)) (g : Finset (Finset I) → M) :
    (∑ z ∈ K.powerset, ((-1:ℤ)^z.card) • g (D.filter (hit z))) =
    ∑ T∈D.powerset, ((-1:ℤ)^T.card) •
      ∑ z ∈ K.powerset with (∀ A∈T, hit z A), ((-1:ℤ)^z.card) • mob g T := by
  have e (z : Finset I) :
      g (D.filter (hit z)) = ∑ T∈D.powerset, if (∀ A∈T, hit z A) then
          ((-1:ℤ)^T.card) • mob g T else 0 :=
    (inversion g _).symm.trans (restricted D z _)
  simp_rw [e,Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro z _
  split
  · rw [smul_comm]
  exact smul_zero _

theorem select_masks (U : AddSubgroup M) (K : Finset I) (D : Finset (Finset I))
    (g : Finset (Finset I) → M)
    (hi : ∀ T⊆D, K.card ≤ T.card → mob g T ∈ U)
    (low : ∀ T⊆D, mob g T + mob g T ≠ 0 → ∀ A∈T, A.card ≤ 1) :
    (∑ z ∈ K.powerset, ((-1:ℤ)^z.card) • g (D.filter (hit z))) ∈ U := by
  rw [combine_masks]
  apply U.sum_mem
  intro T h
  apply U.zsmul_mem
  rcases le_or_gt K.card T.card with l|l
  · exact U.sum_mem fun _ _ => U.zsmul_mem (hi _ (mem_powerset.mp h) l) _
  rw [lower_zero l _ (low _ (mem_powerset.mp h))]
  exact U.zero_mem

end
end Multislice
