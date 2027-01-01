import Article.Cube

/-! The unnormalized balanced-step eigenvalues. Multiplying a character
by the sum of the coordinates gives a two-step recurrence, without a
choice of representatives for the complement classes. -/
namespace OrthoColor
open Finset
open scoped symmDiff
noncomputable section
set_option maxHeartbeats 600000

variable {n : ℕ}

def eig (s : Vertex n) := ∑ z ∈ bal n, χ s z
def shift (s : Vertex n) : ℝ := (bal n).card + ((n:ℝ)-1)*eig s

@[simp] theorem eig_empty (n : ℕ) : eig (∅ : Vertex n) = (bal n).card := by simp [eig]

theorem eig_invariant (s t : Vertex n) (h : s.card = t.card) : eig s = eig t := by
  let e : {i : Fin n // i ∈ s} ≃ {i : Fin n // i ∈ t} := Finset.equivOfCardEq h
  let f := Equiv.extendSubtype e
  have eq : s.map f.toEmbedding = t := by
    apply eq_of_subset_of_card_le _ (by rw [card_map,h])
    exact fun i hi => by
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
      exact Equiv.extendSubtype_mem e a ha
  unfold eig
  refine sum_bij' (fun z _ => z.map f.toEmbedding) (fun z _ => z.map f.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro z hz; simpa [bal] using (show z.card = _ from (mem_powersetCard.mp hz).2)
  · intro z hz; simpa [bal] using (show z.card = _ from (mem_powersetCard.mp hz).2)
  · intro z _;ext i;simp
  · intro z _;ext i;simp
  · intro z _
    rw [←eq,χ,χ,prod_map]
    apply prod_congr rfl
    intro i _
    simp [coord]

theorem full_sign (s : Vertex n) : χ univ s = (-1:ℝ)^s.card := by simp [χ_count]

theorem χ_compl (s x : Vertex n) : χ sᶜ x = χ s x * χ univ x := by
  have h : sᶜ = s ∆ univ := by ext;simp [mem_symmDiff]
  rw [h,χ_diff_left]

theorem χ_bal (dn : 4 ∣ n) {z : Vertex n} (hz : z ∈ bal n) : χ univ z = 1 := by
  obtain ⟨l,hl⟩ := dn
  rw [full_sign,(mem_powersetCard.mp hz).2,show n/2 = 2*l by omega,pow_mul]
  norm_num

theorem eig_compl (dn : 4 ∣ n) (s : Vertex n) : eig sᶜ = eig s := by
  apply sum_congr rfl
  exact fun z hz => by rw [χ_compl,χ_bal dn hz,mul_one]

theorem harmonic (dn : 2 ∣ n) (s : Vertex n) : ∑ i : Fin n, eig (s ∆ {i}) = 0 := by
  unfold eig
  rw [sum_comm]
  apply sum_eq_zero
  intro z hz
  simp_rw [χ_diff_left,χ_single]
  rw [←mul_sum,balanced dn hz,mul_zero]

theorem diff_in (s : Vertex n) {i : Fin n} (hi : i ∈ s) : s ∆ {i} = s.erase i := by
  ext j
  by_cases e : j = i <;> simp [mem_symmDiff,e,hi]

theorem diff_out (s : Vertex n) {i : Fin n} (hi : i ∉ s) : s ∆ {i} = insert i s := by
  ext j
  by_cases e : j = i <;> simp [mem_symmDiff,e,hi]

theorem single_eig (dn : 2 ∣ n) (s : Vertex n) (h : s.card = 1) : eig s = 0 := by
  have e := harmonic dn (∅ : Vertex n)
  have eq (i : Fin n) : eig ((∅ : Vertex n) ∆ {i}) = eig s :=
    eig_invariant _ _ (by rw [diff_out _ (notMem_empty _),h];simp)
  simp_rw [eq] at e
  have hn : 0 < n := by
    have : s.card ≤ n := by simpa using card_le_univ s
    omega
  simpa [hn.ne'] using e

theorem recurrence (dn : 2 ∣ n) (t s : Vertex n) (h : s.card = t.card + 2) :
    ((t.card:ℝ)+1) * eig t + ((n:ℝ)-t.card-1) * eig s = 0 := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<s.card)
  let r := s.erase a
  have hr : r.card = t.card + 1 := by rw [card_erase_of_mem ha,h];omega
  have lo : ∑ i ∈ r, eig (r ∆ {i}) = ((t.card:ℝ)+1) * eig t := by
    have e (i) (hi : i ∈ r) := eig_invariant (r ∆ {i}) t
      (by rw [diff_in _ hi,card_erase_of_mem hi,hr];omega)
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,hr,Nat.cast_add,Nat.cast_one]
  have up : ∑ i ∈ rᶜ, eig (r ∆ {i}) = ((n:ℝ)-t.card-1) * eig s := by
    have e (i) (hi : i ∈ rᶜ) := eig_invariant (r ∆ {i}) s
      (by rw [diff_out _ (mem_compl.mp hi),card_insert_of_notMem (mem_compl.mp hi),hr,h])
    have le : r.card ≤ n := by simpa using card_le_univ r
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub le,hr,
      Nat.cast_add,Nat.cast_one,←sub_sub]
  rw [←lo,←up,sum_add_sum_compl,harmonic dn]

end
end OrthoColor
