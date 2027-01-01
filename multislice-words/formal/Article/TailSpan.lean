import Article.Expansion

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1260000
variable {I B P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    {R K : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
    {ν : B → ℕ} {d : ℕ}

def used (R : Finset I) (L : I → Finset I) := (R.image L).erase ∅
def toggle (A : Finset I) : Finset I := if h : A.Nonempty then {h.choose} else ∅

omit [Fintype I] in
theorem toggle_mem {A : Finset I} (ne : A≠∅) : toggle A ⊆ A ∧ bit A (toggle A)=1 := by
  have h := ne_empty_iff_nonempty.mp ne
  rw [toggle,dite_eq_left h]
  exact ⟨singleton_subset_iff.mpr h.choose_spec,by simp [bit,h.choose_spec]⟩

namespace Pattern
variable (C : Pattern R S f d)
def altWord (i : I) := C.w (toggle (C.L i)) i

theorem ingredients {A} (a : A ∈ used R C.L) :
    A ≠ ∅ ∧ A ⊆ C.K ∧ group C.L A ⊆ R ∧ ∃ j∈R,C.L j=A := by
  obtain ⟨n,h⟩ := mem_erase.mp a
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  refine ⟨n,C.law.sub i,fun j e => ?_,i,hi,rfl⟩
  by_contra r
  exact n ((mem_group.mp e).symm.trans (C.law.outside j r))

theorem equal_groups {A} (a : A ∈ used R C.L) :
    content (group C.L A) (C.w ∅) = content (group C.L A) C.altWord := by
  obtain ⟨n,k,sub,_⟩ := C.ingredients a
  have e := C.law.groups A _ ((toggle_mem n).1.trans k)
  have g : (R.filter fun i => C.L i=A) = group C.L A := by
    ext i
    rw [mem_filter,mem_group]
    exact ⟨And.right,fun h => ⟨sub (mem_group.mpr h),h⟩⟩
  rw [g] at e
  rw [←e]
  funext b
  exact sum_congr rfl fun i hi => by rw [altWord,mem_group.mp hi]

theorem read (z) (a : z⊆C.K) :
    C.w z = mix C.L ((used R C.L).filter (hit z)) (C.w ∅) C.altWord := by
  funext i
  unfold mix
  split
  next e =>
    obtain ⟨u,t⟩ := mem_filter.mp e
    have n := (C.ingredients u).1
    exact (C.law.reads i z a _ ((toggle_mem n).1.trans (C.law.sub i))).mpr
      ((show bit (C.L i) z = 1 from t).trans (toggle_mem n).2.symm)
  next e =>
    apply (C.law.reads _ _ a _ (empty_subset _)).mpr
    have zero : bit (C.L i) ∅=0 := by simp [bit]
    rw [zero]
    by_contra n
    have p : bit (C.L i) z=1 := by unfold bit at *;omega
    have neq : C.L i ≠ ∅ := fun g => by simp [bit,g] at n
    have r : i∈R := by by_contra k;exact neq (C.law.outside i k)
    exact e (mem_filter.mpr ⟨mem_erase.mpr ⟨neq,mem_image_of_mem _ r⟩,p⟩)

theorem sum_rule :
    array S f = ∑ z∈C.K.powerset, ((-1:ℤ)^z.card) • dot (C.w z) (f (C.w ∅)) := by
  let _ : DecidableEq (Word I B) := fun _ _ => Classical.propDecidable _
  conv_lhs => rw [array,C.support,sum_image C.inj]
  apply sum_congr rfl
  intro z a
  rw [C.sign _ (mem_powerset.mp a)]
  funext y
  rw [Pi.smul_apply,dot,dot]
  split <;> simp

theorem span [Nonempty (I → P)] (b : ∀ a, μ a ≤ 2) (len : R.card = size μ)
    (card : d=twos μ) (v : content univ (C.w ∅)=ν) : array S f ∈ localCode R G μ ν := by
  let g (T) := dot (mix C.L T (C.w ∅) C.altWord) (f (C.w ∅))
  have e := C.sum_rule
  rw [e,show (∑ z∈C.K.powerset, ((-1:ℤ)^z.card) • dot (C.w z) (f (C.w ∅))) =
      ∑ z∈C.K.powerset, ((-1:ℤ)^z.card) • g ((used R C.L).filter (hit z)) from
        sum_congr rfl fun z t => by rw [C.read z (mem_powerset.mp t)]]
  apply select_masks
  · intro T inc size
    rw [C.card,card] at size
    exact diff_mem _ b len size (fun A a => (C.ingredients (inc a)).2.2.1) v
      (fun A a => C.equal_groups (inc a))
  intro T inc nd A a
  obtain ⟨i,_,rfl⟩ := (C.ingredients (inc a)).2.2.2
  apply C.law.single _ i
  intro e
  apply nd
  unfold mob
  rw [←sum_add_distrib]
  apply sum_eq_zero
  intro z _
  rw [←smul_add]
  have k : g z + g z=0 := by
    funext y
    simp only [g,Pi.add_apply,Pi.zero_apply,dot];split <;> simp [e]
  rw [k,smul_zero]

#print axioms span
end Pattern
end
end Multislice
