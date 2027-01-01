import Article.Differences

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1180000
variable {I B P G : Type} [Fintype I] [Fintype P] [AddCommGroup G] [Nonempty (I → P)]
    {L : I → Finset I} {M : Finset (Finset I)} {R : Finset I} {μ : P → ℕ}
    {x y : Word I B} {ν : B → ℕ}

theorem diff_mem (c : G) (b : ∀ a, μ a≤2) (len : R.card=size μ)
    (k : twos μ ≤ M.card)
    (inc : ∀ A∈M, group L A ⊆ R)
    (cx : content univ x = ν)
    (same : ∀ A∈M, content (group L A) x=content (group L A) y) :
    diff L M x y c ∈ localCode R G μ ν := by
  induction M using Finset.induction_on generalizing R μ x with
  | empty =>
    have e := Nat.eq_zero_of_le_zero (by simpa using k : twos μ≤0)
    have a : mix L ∅ x y=x := by ext;simp [mix]
    simpa only [diff,powerset_empty,sum_singleton,card_empty,pow_zero,one_smul,a] using
      dot_mem (no_twos b e) len _ cx c
  | @insert A M n ih =>
    rw [insert_diff n]
    have sa := same A (mem_insert_self _ _)
    have sub := inc A (mem_insert_self _ _)
    have iM := fun T (h : T∈M) => inc T (mem_insert_of_mem h)
    have sem (z : Word I B) (eq : ∀ i, i∉group L A → x i=z i) (T) (h : T∈M) :
        content (group L T) z=content (group L T) y := by
      rw [←same T (mem_insert_of_mem h)]
      funext u
      apply sum_congr rfl
      intro i hi
      have ne : i∉group L A := fun e =>
        n (((mem_group.mp hi).symm.trans (mem_group.mp e)) ▸ h)
      rw [eq _ ne]
    have out (i) (a : i∉group L A) : x i=mix L {A} x y i := by
      simp only [mix,mem_singleton,ite_eq_right (mt mem_group.mpr a)]
    by_cases zero : twos μ=0
    · have sm : twos μ ≤ M.card := by omega
      exact (localCode R G μ ν).sub_mem (ih b len sm iM cx (sem x (fun _ _ => rfl)))
        (ih b len sm iM ((singleton_content x y sa).trans cx) (sem _ out))
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    have two : μ a=2 := (mem_filter.mp ha).2
    have sm : twos (remove μ a) ≤ M.card := by
      rw [fewer_twos two,card_insert_of_notMem n] at k;omega
    have bs (p) : remove μ a p ≤ 2 := by
      by_cases e : p=a <;> simp [remove,e,b]
    let CX (z : Word I B) : Prop := content univ z = ν ∧
      (∀ i, i∉group L A → x i=z i) ∧
      diff L M x y c - diff L M z y c ∈ localCode R G μ ν
    have run : CX (mix L {A} x y) := by
      apply exchange_chain (K:=group L A) (x:=x) _ out CX
        ⟨cx,(fun _ _ => rfl),by simp⟩
      · rintro z ⟨cz,eq,m⟩ i hi j hj ne
        have d : ({i,j}:Finset I) ⊆ R := insert_subset (sub hi) (singleton_subset_iff.mpr (sub hj))
        have sz : ({i,j}:Finset I).card = μ a := (card_pair ne).trans two.symm
        have len' : (R \ {i,j}).card = size (remove μ a) := by
          rw [card_sdiff_of_subset d,len,←remove_sum μ a,sz,Nat.add_sub_cancel]
        have inc' (T) (h : T∈M) : group L T ⊆ R \ {i,j} := by
          intro r hr
          have l : r∉group L A := fun t =>
            n (((mem_group.mp hr).symm.trans (mem_group.mp t)) ▸ h)
          exact mem_sdiff.mpr ⟨iM _ h hr,fun e =>
            l (insert_subset hi (singleton_subset_iff.mpr hj) e)⟩
        have mv := add_block d sz (ih bs len' sm inc' cz (sem _ eq))
        have l : L i∉M := (mem_group.mp hi).symm ▸ n
        have r : L j∉M := (mem_group.mp hj).symm ▸ n
        rw [pair_diff l r ne] at mv
        refine ⟨(content_perm _ _).trans cz,?_,?_⟩
        · intro p hp
          exact (eq p hp).trans (sw_out z (i:=i) (j:=j) (k:=p) (fun e => hp (e.symm ▸ hi))
            (fun e => hp (e.symm ▸ hj))).symm
        simpa only [sub_add_sub_cancel] using (localCode R G μ ν).add_mem m mv
      rw [sa]
      funext u
      exact sum_congr rfl fun i hi => by simp [mix,mem_group.mp hi]
    exact run.2.2

#print axioms diff_mem
end
end Multislice
