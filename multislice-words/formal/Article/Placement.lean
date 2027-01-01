import Article.PackStep

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 870000
variable {I B P : Type} [Fintype P] {R : Finset I} {μ : P → ℕ} {x : Word I B}

def uses (R : Finset I) (x : Word I B) (T : Finset B) := R.filter fun i => x i∈T
def Fits (R : Finset I) (x : Word I B) (μ : P → ℕ) :=
  ∀ T : Finset B, (uses R x T).card ≤ budget μ T.card

structure Placement (R : Finset I) (x : Word I B) (μ : P → ℕ) (b : I → P) : Prop where
  slots : ∀ u, (R.filter (fun i => b i=u)).card = μ u
  inj : ∀ i ∈ R, ∀ j ∈ R, b i=b j → x i=x j → i=j

theorem fits_of (t : B) (K : Finset P) (feas : Fits R x μ)
    (hK : K.card = (R.filter (fun i => x i=t)).card) (g : Largest μ K) :
    Fits (R.filter (fun i => x i≠t)) x (dec μ K) := by
  intro T
  have h : uses (R.filter (fun i => x i≠t)) x T ⊆ uses R x T := by
    simp only [uses];exact filter_subset_filter _ (filter_subset _ _)
  apply feasible_dec g ((card_le_card h).trans (feas T))
  have e : uses (R.filter (fun i => x i≠t)) x T ∪ R.filter (fun i => x i=t) =
      uses R x (insert t T) := by
    ext i
    simp only [uses,mem_union,mem_filter,mem_insert]
    tauto
  have dis : Disjoint (uses (R.filter (fun i => x i≠t)) x T) (R.filter (fun i => x i=t)) := by
    rw [disjoint_left]
    exact fun i a b => (mem_filter.mp (mem_filter.mp a).1).2 (mem_filter.mp b).2
  rw [hK,←card_union_of_disjoint dis,e]
  exact (feas _).trans (sum_le_sum fun i _ => min_le_min (card_insert_le _ _) le_rfl)

omit [Fintype P] in
theorem distinct_slots {A : Finset I} {K : Finset P} [Nonempty P] (h : K.card=A.card) :
    ∃ b : I → P, (∀ i ∈ A, ∀ j ∈ A, b i=b j → i=j) ∧
    ∀ u, (A.filter (fun i => b i=u)).card = if u∈K then 1 else 0 := by
  let e : A ≃ K := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using h.symm)
  let b := fun i => if m : i∈A then (e ⟨i,m⟩).val else Classical.arbitrary P
  have inj (i) (hi : i∈A) (j) (hj : j∈A) (a : b i=b j) : i=j := by
    simp only [b,dite_eq_left hi,dite_eq_left hj] at a
    exact congrArg Subtype.val (e.injective (Subtype.ext a))
  refine ⟨b,inj,fun u => ?_⟩
  split
  next hu =>
    obtain ⟨⟨i,hi⟩,he⟩ := e.surjective ⟨u,hu⟩
    have k : b i=u := by simp [b,hi,he]
    apply card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    rw [mem_filter,mem_singleton]
    exact ⟨fun p => inj _ p.1 _ hi (p.2.trans k.symm),by rintro rfl;exact ⟨hi,k⟩⟩
  next hu =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i a
    obtain ⟨hi,hb⟩ := mem_filter.mp a
    rw [←hb] at hu
    exact hu (by simp only [b,dite_eq_left hi];exact (e _).property)

theorem place [Nonempty P] (feas : Fits R x μ) (len : R.card = size μ) :
    ∃ b : I → P, Placement R x μ b := by
  induction R using WellFounded.induction (measure (fun U : Finset I => U.card)).wf generalizing μ with
  | h R ih =>
    rcases R.eq_empty_or_nonempty with rfl|ne
    · have z (a) : μ a = 0 := by
        have d : μ a ≤ size μ := single_le_sum (f:=μ) (fun _ _ => Nat.zero_le _) (mem_univ a)
        rw [←len,card_empty] at d;omega
      exact ⟨fun _ => Classical.arbitrary P,fun a => by simp [z],by simp⟩
    obtain ⟨i,hi⟩ := ne
    let t := x i
    let A := R.filter fun j => x j=t
    let Q := R.filter fun j => x j≠t
    have la : A.card ≤ budget μ 1 := by simpa [uses,A] using feas {t}
    obtain ⟨K,hK,g⟩ := largest μ la
    have pa : 0<A.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    have total : A.card + Q.card = R.card := card_filter_add_card_filter_not _
    have l : Q.card < R.card := by omega
    have q : Q.card = size (dec μ K) := by have := sum_dec g;omega
    obtain ⟨b,v⟩ := ih Q l (fits_of t K feas hK g) q
    obtain ⟨a,e,k⟩ := distinct_slots hK
    let c := fun j => if x j=t then a j else b j
    refine ⟨c,?_,?_⟩
    · intro u
      have p := card_filter_add_card_filter_not (s:=R.filter fun i => c i=u) (fun i => x i=t)
      have h1 : (R.filter (fun i => c i=u)).filter (fun i => x i=t) =
          A.filter (fun i => a i=u) := by
        ext j;by_cases he : x j=t <;> simp [A,c,he]
      have h2 : (R.filter (fun i => c i=u)).filter (fun i => ¬x i=t) =
          Q.filter (fun i => b i=u) := by
        ext j;by_cases he : x j=t <;> simp [Q,c,he]
      rw [←p,h1,h2,k,v.slots,dec]
      split
      next hu => have := g.pos u hu;omega
      omega
    intro j hj l hl eq s
    by_cases h : x j=t
    · have f := s.symm.trans h
      simp only [c,h,f,ite_true] at eq
      exact e _ (mem_filter.mpr ⟨hj,h⟩) _ (mem_filter.mpr ⟨hl,f⟩) eq
    have f := s.symm.trans_ne h
    simp only [c,ite_eq_right h,ite_eq_right f] at eq
    exact v.inj _ (mem_filter.mpr ⟨hj,h⟩) _ (mem_filter.mpr ⟨hl,f⟩) eq s

#print axioms place
end
end Multislice
