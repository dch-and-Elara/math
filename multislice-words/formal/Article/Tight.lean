import Article.ElemLift

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

omit [Fintype B] in
theorem Pattern.small_cell (C : Pattern R S f d) (h : (active R S).card ≤ 2*d)
    {U} (m : U∈used R C.L) : (C.cell U).card=2 := by
  have g := C.two_per_form m
  by_contra n
  have l := sum_lt_sum (s:=used R C.L) (f:=fun _ => 2) (g:=fun T => (C.cell T).card)
    (fun _ h => C.two_per_form h) ⟨_,m,lt_of_le_of_ne g (Ne.symm n)⟩
  rw [sum_const,smul_eq_mul,←C.blocks_count] at l
  have k := card_le_card C.basis_sub
  rw [C.basis_card] at k
  omega

omit [Fintype B] in
theorem Pattern.pair_block (C : Pattern R S f d) (h : (active R S).card ≤ 2*d) (e : 0 < d)
    (tail : Tail R S f d) : ∃ K, Block R S f K ∧ K.card=2 := by
  obtain ⟨p,k⟩ := card_pos.mp (C.card.symm ▸ e : 0<C.K.card)
  have s := singleton_subset_iff.mpr k
  have n := C.small_cell h (C.basis_sub (mem_image_of_mem _ k))
  let U := C.cell {p}
  have m0 : {p} ≠ (∅:Finset I) := (singleton_nonempty _).ne_empty
  have u : U⊆R := C.cell_in m0
  have v (i) (hi : i∈U) : (letters S i).card=2 := by
    have l := (C.read_active i).mpr ((mem_group.mp hi).trans_ne m0)
    exact (mem_filter.mp l).2
  refine ⟨U,⟨u,card_pos.mp (by rw [show U.card=2 from n];decide),?_,?_⟩,n⟩
  · exact fun i hi => (v _ hi).trans n.symm
  intro i hi j hj ne
  have eq : ({i,j} : Finset I) = U := eq_of_subset_of_card_le
    (insert_subset hi (singleton_subset_iff.mpr hj)) (n.le.trans (card_pair ne).ge)
  have a := C.point (empty_subset _)
  have b := C.point s
  have t : C.w ∅ i≠C.w {p} i := fun q => by
    have e := (C.law.reads i _ (empty_subset _) _ s).mp q
    simp [mem_group.mp hi,bit] at e
  have out (l) (f : l≠i) (g : l≠j) : C.w ∅ l=C.w {p} l := by
    have z : p∉C.L l := by
      intro ph
      have m := (C.read_active l).mpr (show C.L l≠∅ from ne_empty_iff_nonempty.mpr ⟨p,ph⟩)
      have plain := C.plain.mp (by
        rw [C.richness]
        have := C.many;omega)
      have e : C.L l={p} := eq_singleton_iff_unique_mem.mpr
        ⟨ph,fun r hr => card_le_one.mp (plain l) _ hr _ ph⟩
      have q : l∈U := mem_group.mpr e
      rw [←eq] at q
      simp [f,g] at q
    exact (C.law.reads l _ (empty_subset _) _ s).mpr (by simp [bit,z])
  obtain ⟨l,r⟩ := two_exchange (u hi) (u hj) ne (tail.fixed _ a _ b) out t
  have swp : sw (C.w ∅) i j = C.w {p} := by
    funext k
    by_cases n : k=i
    · rw [n,sw_left,r]
    by_cases q : k=j
    · rw [q,sw_right,l]
    rw [sw_out _ n q,out _ n q]
  exact tail.pair (u hi) (u hj) ⟨_,a,t.trans_eq r.symm,swp.symm ▸ b⟩

theorem elementary [Nonempty (I → P)] (w : Valid R μ S f) (e : S.card=price μ)
    (cnt : (active R S).card ≤ 2*twos μ) : Elementary R μ S := by
  induction R using WellFounded.induction (measure (fun R : Finset I => R.card)).wf generalizing μ S with
  | h R ih =>
    by_cases low : ∀ p, μ p≤1
    · exact Elementary.one w e low
    have ex : ∃ a, 2≤μ a ∧ ∃ K, Block R S f K ∧ K.card=μ a := by
      by_cases g : ∀ p, μ p≤2
      · push Not at low
        obtain ⟨a,ha⟩ := low
        have t : μ a=2 := by have := g a;omega
        have tail : Tail R S f (twos μ) :=
          ⟨w.const,w.fixed,w.nz,tail_marginals w g,e.trans (two_price g)⟩
        have k : 0<twos μ := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,t⟩⟩
        exact ⟨a,ha,by rw [t];exact tail.cube.some.pattern.pair_block cnt k tail⟩
      obtain ⟨a,_,h,b⟩ := get_block w e g
      exact ⟨a,by omega,b⟩
    obtain ⟨a,p,K,A,g⟩ := ex
    obtain ⟨x,m⟩ := w.ne
    have l : (R \ K).card < R.card := by
      rw [card_sdiff_of_subset A.inc]
      have := card_le_card A.inc;omega
    apply Elementary.grow A m g
    apply ih _ l (w.peel A m g) (peel_optimal e A m g)
    rw [A.active_peel m,g] at cnt
    by_cases u : μ a=2
    · rw [fewer_twos u,ite_eq_left u] at cnt;omega
    rw [(remove_tail (a:=a) (μ:=μ) (by omega)).1]
    omega

#print axioms elementary

end
end Multislice
