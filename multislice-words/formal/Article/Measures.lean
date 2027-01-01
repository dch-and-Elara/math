import Article.Observe

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

omit [Fintype B] [Fintype I] in
theorem image_rich {J : I → Finset I} (h : ∀ i∈active R S, ∀ j∈active R S,
    Sep S i j ↔ J i≠J j) :
    Rich R S d ↔ d < ((active R S).image J).card := by
  constructor
  · rintro ⟨U,k,l,t⟩
    have inj : Set.InjOn J U := fun i hi j hj e => by_contra fun n =>
      (h i (k hi) j (k hj)).mp (t i hi j hj n) e
    exact l.trans_le ((card_image_iff.mpr inj).ge.trans (card_le_card (image_mono J k)))
  intro l
  let T := (active R S).image J
  choose r m e using fun t : T => mem_image.mp t.property
  have inj : Function.Injective r := fun a b eq =>
    Subtype.ext ((e a).symm.trans ((congrArg J eq).trans (e b)))
  refine ⟨T.attach.image r,?_,?_,?_⟩
  · intro i hi;obtain ⟨t,_,rfl⟩ := mem_image.mp hi;exact m t
  · rw [card_image_of_injective _ inj,card_attach];exact l
  intro i hi j hj neq
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,rfl⟩ := mem_image.mp hj
  apply (h _ (m a) _ (m b)).mpr
  rw [e,e]
  exact fun p => neq (congrArg r (Subtype.ext p))

namespace Pattern
variable (C : Pattern R S f d)
omit [Fintype B] [Fintype I] in
theorem observed : (active R S).image C.L=used R C.L := by
  ext U
  simp only [mem_erase,used,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(C.read_active _).mp hi,i,(mem_filter.mp hi).1,rfl⟩
  rintro ⟨ne,i,_,rfl⟩
  exact ⟨i,(C.read_active _).mpr ne,rfl⟩

omit [Fintype B] [Fintype I] in
theorem richness : Rich R S d ↔ d < (used R C.L).card := by
  rw [←C.observed]
  exact image_rich (fun i _ j h => C.separated i j h)

omit [Fintype B] [Fintype I] in
theorem basis_sub : C.K.image (fun i => ({i} : Finset I)) ⊆ used R C.L := by
  intro v h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨j,m,e⟩ := C.basis i hi
  exact mem_erase.mpr ⟨(singleton_nonempty _).ne_empty,mem_image.mpr ⟨j,m,e⟩⟩

omit [Fintype B] [Fintype I] in
theorem basis_card : (C.K.image (fun i => ({i} : Finset I))).card=d :=
  (card_image_of_injective _ (fun _ _ => singleton_inj.mp)).trans C.card

omit [Fintype B] in
theorem plain : ¬Rich R S d ↔ ∀ i,(C.L i).card ≤ 1 := by
  rw [C.richness,not_lt]
  have h := C.basis_card
  constructor
  · intro l i
    have eq := eq_of_subset_of_card_le C.basis_sub (l.trans h.ge)
    by_cases n : C.L i=∅
    · simp [n]
    have v : C.L i∈used R C.L := by
      rw [←C.observed];exact mem_image_of_mem _ ((C.read_active i).mpr n)
    rw [←eq] at v
    obtain ⟨j,_,e⟩ := mem_image.mp v
    rw [←e,card_singleton]
  intro p
  refine le_trans (card_le_card ?_) h.le
  intro U u
  obtain ⟨n,member,_,i,_,rfl⟩ := C.ingredients u
  obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.mp n
  exact mem_image.mpr ⟨j,member hj,(eq_singleton_iff_unique_mem.mpr
    ⟨hj,fun a ha => card_le_one.mp (p _) _ ha _ hj⟩).symm⟩

omit [Fintype B] in
theorem two_per_form {U} (h : U∈used R C.L) : 2 ≤ (C.cell U).card := by
  obtain ⟨n,_,_,i,_,e⟩ := C.ingredients h
  have r := C.route (A:=fun _ _ => True) (C.point (empty_subset _)) (by intro _ _ _;trivial)
    n ⟨i,mem_group.mpr e⟩
  obtain ⟨W,l,σ,cy,z,_⟩ := r.cycle
  rw [z] at l
  exact cy.two_le_card_supportFinset.trans (card_le_card l)

omit [Fintype B] in
theorem blocks_count :
    (active R S).card = ∑ U∈used R C.L,(C.cell U).card := by
  have e : active R S = (used R C.L).biUnion C.cell := by
    ext i
    rw [mem_biUnion,C.read_active]
    constructor
    · intro n
      exact ⟨C.L i,mem_erase.mpr ⟨n,mem_image.mpr ⟨i,(mem_filter.mp ((C.read_active i).mpr n)).1,rfl⟩⟩,
        mem_group.mpr rfl⟩
    rintro ⟨A,h,t⟩
    rw [mem_group.mp t];exact (C.ingredients h).1
  rw [e,card_biUnion (fun _ _ _ _ ne => C.pairwise ne)]

omit [Fintype B] in
theorem many : 2*(used R C.L).card ≤ (active R S).card := by
  rw [C.blocks_count,mul_comm,←smul_eq_mul,←sum_const]
  exact sum_le_sum (fun _ m => C.two_per_form m)

end Pattern

end
end Multislice
