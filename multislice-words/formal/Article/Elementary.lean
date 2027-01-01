import Article.Measures

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

def Elementary (R : Finset I) (μ : P → ℕ) (S : Finset (Word I B)) :=
  ∃ b : I → P, ∃ x : Word I B, Fills R μ b ∧
    (∀ i∈R, ∀ j∈R, b i=b j → x i=x j → i=j) ∧
    S = univ.image (fun σ : young (label R b) => x ∘ σ.val)

omit [Fintype P] [Fintype B] in
theorem elementary_iff :
    Elementary univ μ S ↔ ∃ (b : I → P) (x : Word I B), Placement univ x μ b ∧
      S=univ.image (fun σ : young b => x ∘ σ.val) := by
  have z (b : I → P) : young (label univ b) = young b := by
    ext σ
    change (∀ i, label univ b (σ i) = label univ b i) ↔ ∀ i,b (σ i)=b i
    simp [label]
  have g (b : I → P) (x : Word I B) : univ.image (fun σ : young (label univ b) => x ∘ σ.val) =
      univ.image (fun σ : young b => x ∘ σ.val) := by
    let f := fun H : Subgroup (Perm I) => univ.image (fun σ : H => x ∘ σ.val)
    exact congrArg f (z b)
  unfold Elementary
  simp_rw [g]
  exact exists_congr fun b => exists_congr fun x => by
    rw [←and_assoc];exact and_congr_left fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.slots,h.inj⟩⟩

omit [Fintype P] [Fintype B] in
theorem active_slot {b : I → P} (x : Word I B) (h : Placement univ x μ b)
    (i : I) :
    (letters (univ.image fun σ : young b => x ∘ σ.val) i).card = μ (b i) := by
  let U := univ.filter (fun j => b j=b i)
  have e : letters (univ.image fun σ : young b => x ∘ σ.val) i = U.image x := by
    ext t;constructor
    · intro m
      obtain ⟨_,k,rfl⟩ := mem_image.mp m
      obtain ⟨σ,_,rfl⟩ := mem_image.mp k
      exact mem_image.mpr ⟨σ.val i,mem_filter.mpr ⟨mem_univ _,stays σ _⟩,rfl⟩
    intro m
    obtain ⟨j,k,rfl⟩ := mem_image.mp m
    let σ : young b := ⟨swap i j,swap_mem (mem_filter.mp k).2.symm⟩
    exact mem_image.mpr ⟨_,mem_image_of_mem (fun ρ : young b => x ∘ ρ.val) (mem_univ σ),
      congrArg x (swap_apply_left i j)⟩
  have inj : Set.InjOn x U := fun p a q u => h.inj _ (mem_univ _) _ (mem_univ _)
    ((mem_filter.mp a).2.trans (mem_filter.mp u).2.symm)
  rw [e,card_image_iff.mpr inj]
  exact h.slots _

omit [Fintype B] in
theorem Elementary.active_count (el : Elementary univ μ S) :
    (active univ S).card = 2*twos μ := by
  obtain ⟨b,x,h,rfl⟩ := elementary_iff.mp el
  have eq : active univ (univ.image fun σ : young b => x ∘ σ.val) =
      univ.filter fun i => μ (b i)=2 := by
    ext i;rw [active,mem_filter,mem_filter,active_slot x h]
  let L := univ.filter fun a => μ a=2
  have s : (univ.filter fun i => μ (b i)=2) = uses univ b L := by ext;simp [L,uses]
  rw [eq,s,total_uses]
  have g (u) (m : u∈L) : content univ b u=2 := by
    rw [content,sum_boole,Nat.cast_id,h.slots,(mem_filter.mp m).2]
  rw [sum_congr rfl g,sum_const,smul_eq_mul,mul_comm];rfl

theorem alt_orbit {b : I → P} {c : G} (h : Placement univ x μ b) (n : c≠0) :
    supp (alt b x c) = univ.image (fun σ : young b => x ∘ σ.val) := by
  ext y;rw [mem_supp,mem_image]
  constructor
  · intro e;obtain ⟨σ,h⟩ := alt_outside e;exact ⟨σ,mem_univ _,h.symm⟩
  rintro ⟨σ,_,rfl⟩;rw [alt_value h];exact twist_ne _ n

omit [Fintype P] [Fintype B] in
theorem alt_not_zero {b : I → P} {c : G} (shape : Shape b μ)
    (n : alt b x c≠0) : Placement univ x μ b := by
  refine ⟨shape,fun i _ j _ h e => ?_⟩
  by_contra k
  exact n (alt_doubled k h e c)

end
end Multislice
