import OddWheelActualSimpleInduction

/-! The simple odd-wheel inequality on the literal root-star complement,
without arbitrary root-score premises. The partition is on actual unique
spoke partners and uses the two actual rim bits at the root. -/
namespace MFS.OddWheelRooted
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates
open MFS.OddWheelWorstRoot.Coordinates.AffineChart
open MFS.OddWheelCurvature
open Finset
open scoped BigOperators
noncomputable section

theorem complement_zero : b 0=0 := by simp [b]

private theorem complement_along {u v : ℝ} (hu : 0≤u) (huv : u≤v)
    (hv : v≤1) (hp : 0<v) : (u/v)*b v≤b u := by
  have ha : 0≤u/v := div_nonneg hu hp.le
  have hb : 0≤1-u/v := sub_nonneg.mpr ((div_le_one hp).mpr huv)
  have hc := Real.concaveOn_negMulLog.2
    (show (1-v:ℝ)∈Set.Ici 0 by exact sub_nonneg.mpr hv)
    (show (1:ℝ)∈Set.Ici 0 from Set.mem_Ici.mpr zero_le_one)
    ha hb (by ring : u/v+(1-u/v)=1)
  have he : (u/v)*(1-v)+(1-u/v)*1=1-u := by field_simp; ring
  simp only [smul_eq_mul] at hc
  rw [he] at hc
  simpa [b] using hc

theorem complement_subadditive {A : Type*} (s : Finset A) (p : A→ℝ)
    (hn : ∀ i∈s,0≤p i) (ht : (∑ i ∈ s,p i)≤1) :
    b (∑i ∈ s,p i)≤∑i ∈ s,b (p i) := by
  let T := ∑ i∈s,p i
  have hnT : 0≤T := Finset.sum_nonneg hn
  by_cases hz : T=0
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz
    change b T≤_
    rw [hz,complement_zero]
    exact le_of_eq (Finset.sum_eq_zero (fun i hi=>by rw [hall i hi,complement_zero])).symm
  · have hp : 0<T := lt_of_le_of_ne hnT (Ne.symm hz)
    have hm (i) (hi : i∈s) : p i≤T := Finset.single_le_sum hn hi
    have hh := Finset.sum_le_sum fun i hi=>complement_along (hn i hi) (hm i hi) ht hp
    rw [← Finset.sum_mul,← Finset.sum_div] at hh
    change T/T*b T≤_ at hh
    rwa [div_self hz,one_mul] at hh

private theorem canonical_partition {r : ℕ} (j k : Vertex r) :
    (j≠k ↔ canonicalRim j (pred k)=true ∨ canonicalRim j k=true) ∧
    ¬(canonicalRim j (pred k)=true ∧ canonicalRim j k=true) := by
  have h := (canonical j).cover k
  change (if j=k then (1:ℤ) else 0)+bit (canonicalRim j (pred k))+bit (canonicalRim j k)=1 at h
  by_cases hp : j=k <;> cases hL : canonicalRim j (pred k) <;>
    cases hR : canonicalRim j k <;> simp_all [bit]

private theorem root_actual_sum {r : ℕ} (P : Law r) (k : Vertex r) :
    W P (some k) = (∑ i ∈ Finset.univ.erase k,b (spoke P i)) +
      ∑ i ∈ (Finset.univ.erase k).erase (pred k),b (rimMass P i) := by
  classical
  unfold W
  rw [Fintype.sum_sum_type]
  have hz : (none : Node r)≠some k := by intro h; cases h
  have hn (j : Vertex r) : next j=k ↔ j=pred k := by
    constructor
    · intro h
      rw [← h,pred_next]
    · intro h
      rw [h,next_pred]
  simp only [incident,source,target,edgeMass,hz,Option.some.injEq,false_or,hn]
  congr 1
  · have he : (Finset.univ.filter fun i : Vertex r=>i≠k)=Finset.univ.erase k := by
      ext i; simp
    calc
      _ = ∑ i : Vertex r, if i≠k then b (spoke P i) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i=k <;> simp [h]
      _ = _ := by rw [← Finset.sum_filter,he]
  · have he : (Finset.univ.filter fun i : Vertex r=>¬(i=k ∨ i=pred k)) =
        (Finset.univ.erase k).erase (pred k) := by
      ext i
      simp [and_comm]
    calc
      _ = ∑ i : Vertex r, if ¬(i=k ∨ i=pred k) then b (rimMass P i) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i=k ∨ i=pred k <;> simp [h]
      _ = _ := by rw [← Finset.sum_filter,he]

theorem actual_rim_minus_hub {r : ℕ} (hr : 1≤r) (P : Law r) (k : Vertex r) :
    W P (some k)-W P none =
      (∑ i ∈ Finset.univ.erase k,b (spoke P i))-b (rimMass P (pred k))-b (rimMass P k) := by
  have hn : pred k∈(Finset.univ : Finset (Vertex r)).erase k := by simp [pred_ne hr k]
  have h1 := Finset.sum_erase_add (Finset.univ.erase k) (fun i=>b (rimMass P i)) hn
  have h2 := Finset.sum_erase_add Finset.univ (fun i=>b (rimMass P i)) (Finset.mem_univ k)
  rw [root_actual_sum,W_hub]
  linarith only [h1,h2]

theorem actual_hub_is_worst {r : ℕ} (hr : 1≤r) (P : Law r) (k : Vertex r) :
    W P none≤W P (some k) := by
  classical
  let A := Finset.univ.filter fun j : Vertex r=>canonicalRim j (pred k)=true
  let B := Finset.univ.filter fun j : Vertex r=>canonicalRim j k=true
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun j hA hB =>
    (canonical_partition j k).2 ⟨(Finset.mem_filter.mp hA).2,(Finset.mem_filter.mp hB).2⟩
  have hu : A∪B=Finset.univ.erase k := by
    ext j
    simp only [A,B,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_erase,and_true]
    exact (canonical_partition j k).1.symm
  have ha : (∑ j ∈ A,spoke P j)=rimMass P (pred k) := by
    change (∑ j ∈ (univ.filter fun j : Vertex r=>canonicalRim j (pred k)=true),spoke P j)=_
    rw [Finset.sum_filter]
    exact congrFun (signedRim_on_law P) (pred k)
  have hb : (∑ j ∈ B,spoke P j)=rimMass P k := by
    change (∑ j ∈ (univ.filter fun j : Vertex r=>canonicalRim j k=true),spoke P j)=_
    rw [Finset.sum_filter]
    exact congrFun (signedRim_on_law P) k
  have hmass (S : Finset (Vertex r)) : (∑ j ∈ S,spoke P j)≤1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _=>spoke_nonneg P j)).trans_eq (spoke_sum P)
  have hcut := Finset.sum_union (f:=fun j=>b (spoke P j)) hAB
  rw [hu] at hcut
  have h1 := complement_subadditive A (spoke P) (fun i _=>spoke_nonneg P i) (hmass A)
  have h2 := complement_subadditive B (spoke P) (fun i _=>spoke_nonneg P i) (hmass B)
  rw [ha] at h1
  rw [hb] at h2
  linarith only [h1,h2,hcut,actual_rim_minus_hub hr P k]

theorem actual_simple_wheels_all_roots {r : ℕ} (hr : 1≤r) (P : Law r) (v : Node r) :
    D P≤K0*W P v := by
  have h := actual_simple_wheel_hub r hr P
  cases v with
  | none => exact h
  | some k => exact h.trans (mul_le_mul_of_nonneg_left (actual_hub_is_worst hr P k)
      (by linarith only [K0_bounds.1]))

#print axioms complement_subadditive
#print axioms actual_rim_minus_hub
#print axioms actual_hub_is_worst
#print axioms actual_simple_wheels_all_roots
end
end MFS.OddWheelRooted
