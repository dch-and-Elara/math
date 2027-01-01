import Article.Merge

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

variable {H : Finset (Finset I)} {E : Finset I → Finset I} {c : G}

theorem measures [Nonempty (I → P)] (sm : ∀ a,μ a≤2) (len : R.card=size μ)
    (r : Routes R x (any I B) H) (w : Wiring H K E c) (k : K⊆R)
    (d : K.card=twos μ) (n : c≠0) :
    ∃ f, Built R μ x c f ∧ active R (supp f)=H.biUnion id ∧
      (Rich R (supp f) (twos μ) ↔ twos μ < H.card) := by
  obtain ⟨y,z,_⟩ := r.design w (fun _ => trivial)
  obtain ⟨f,g,v⟩ := z.realize sm len d k n
  let u : Finset I → Word I B := choices (names H E) x y
  have base : u ∅=x := by ext;simp [u,choices,bit]
  have law := z.law
  have sep (i : I) : i∈active R (supp f) ↔ names H E i≠∅ := by
    have h : (letters (supp f) i) = (K.powerset.image u).image (· i) := by rw [v];rfl
    have upper : letters (supp f) i ⊆ {x i,y i} := by
      rw [h]
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      obtain ⟨T,_,rfl⟩ := mem_image.mp ha
      change choices _ _ _ _ i ∈ _
      unfold choices;split <;> simp
    have a : x∈supp f := mem_supp.mpr (g.anchor.trans_ne n)
    rw [active,mem_filter]
    constructor
    · rintro ⟨_,e⟩ p
      have l : (letters (supp f) i).card≤1 := by
        rw [h]
        apply card_le_one.mpr
        intro b hb c hc
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
        obtain ⟨T,_,rfl⟩ := mem_image.mp hs
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hc
        obtain ⟨V,_,rfl⟩ := mem_image.mp hs
        simp [u,choices,p,bit]
      omega
    intro ne
    obtain ⟨p,hp⟩ := ne_empty_iff_nonempty.mp ne
    have b : y i∈letters (supp f) i := by
      rw [h]
      exact mem_image.mpr ⟨_,mem_image_of_mem u
        (mem_powerset.mpr (singleton_subset_iff.mpr (z.sub _ hp))),by simp [u,choices,bit,hp]⟩
    exact ⟨z.localize i ne,le_antisymm ((card_le_card upper).trans card_le_two)
      (one_lt_card.mpr ⟨_,mem_letters a i,_,b,z.change _ ne⟩)⟩
  have act : active R (supp f) = H.biUnion id := by
    ext i;rw [sep,mem_biUnion]
    refine ⟨fun m => from_name m,?_⟩
    rintro ⟨T,h,m⟩;rw [r.named E h m];exact w.ne _ h
  have diff (i j) (m : j∈active R (supp f)) :
      Sep (supp f) i j ↔ names H E i ≠ names H E j := by
    constructor
    · rintro ⟨a,ha,b,hb,k,p⟩ e
      rw [v] at ha hb
      obtain ⟨T,t,rfl⟩ := mem_image.mp ha
      obtain ⟨V,u,rfl⟩ := mem_image.mp hb
      have b := (law.reads i _ (mem_powerset.mp t) _ (mem_powerset.mp u)).mp k
      rw [e] at b
      exact p ((law.reads j _ (mem_powerset.mp t) _ (mem_powerset.mp u)).mpr b)
    intro ne
    obtain ⟨T,s,a,b⟩ := bit_distinguish (z.sub i) (z.sub j) ((sep _).mp m) ne
    have q : u T∈supp f := by rw [v];exact mem_image_of_mem u (mem_powerset.mpr s)
    refine ⟨u T,q,u ∅,by rw [base];exact mem_supp.mpr (g.anchor.trans_ne n),?_,?_⟩
    · exact (law.reads i T s ∅ (empty_subset _)).mpr (by simp [a,show bit (names H E i) ∅=0 by simp [bit]])
    intro e
    have h := (law.reads j T s ∅ (empty_subset _)).mp e
    rw [b,show bit (names H E j) ∅=0 by simp [bit]] at h;omega
  refine ⟨f,g,act,?_⟩
  rw [image_rich (J:=names H E) (fun i _ j m => diff i j m),act]
  have e : (H.biUnion id).image (names H E) = H.image E := by
    ext t
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨i,h,rfl⟩
      obtain ⟨V,l,k⟩ := mem_biUnion.mp h
      exact ⟨V,l,(r.named E l k).symm⟩
    rintro ⟨V,l,rfl⟩
    obtain ⟨i,h⟩ := (r.valid V l).1
    exact ⟨i,mem_biUnion.mpr ⟨V,l,h⟩,r.named E l h⟩
  rw [e,card_image_iff.mpr w.inj]

end
end Multislice
