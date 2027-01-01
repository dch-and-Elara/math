import Article.Block

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {I B G : Type} [AddCommGroup G]
    {R K : Finset I} {S : Finset (Word I B)} {f : Word I B → G}

def move (σ : Perm K) (x : Word I B) : Word I B :=
  x ∘ (Perm.ofSubtype (p:=fun i => i∈K) σ)

@[simp] theorem move_in (σ : Perm K) (x : Word I B) {i} (hi : i∈K) :
    move σ x i = x (σ ⟨i,hi⟩).val := by
  rw [move,Function.comp_apply,Perm.ofSubtype_apply_of_mem _ hi]

theorem move_out (σ : Perm K) (x : Word I B) {i} (hi : i∉K) :
    move σ x i = x i := by rw [move,Function.comp_apply,Perm.ofSubtype_apply_of_not_mem _ hi]

theorem move_mul (σ τ : Perm K) (x : Word I B) :
    move (σ*τ) x = move τ (move σ x) := by unfold move;rw [map_mul];rfl

@[simp] theorem move_one (x : Word I B) : move (1:Perm K) x = x := by simp [move]

theorem move_swap (x : Word I B) (i j : K) : move (swap i j) x = sw x i.val j.val := by
  funext l
  by_cases hl : l∈K
  · rw [move_in _ _ hl,sw,Function.comp_apply,swap_apply_def,swap_apply_def]
    split_ifs <;> grind [Subtype.ext_iff]
  have a : l≠i.val := fun e => hl (e.symm ▸ i.property)
  have b : l≠j.val := fun e => hl (e.symm ▸ j.property)
  rw [move_out _ _ hl,sw_out _ a b]

namespace Block
variable (A : Block R S f K) {x y : Word I B}
include A

theorem permute (σ : Perm K) (hx : x∈S) :
    move σ x ∈ S ∧ f (move σ x) = twists σ (f x) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp [hx,twists]
  | mul_swap σ i j n ih =>
    have w := A.flip _ i.property _ j.property (fun e => n (Subtype.ext e)) _ ih.1
    rw [move_mul,move_swap,twist_mul,show twists (swap i j) (f x) = -f x from by convert twist_swap n (f x) using 2;congr 1;exact Subsingleton.elim _ _,show twists σ (-f x) = -twists σ (f x)
      by simp [twists]]
    exact ⟨w.2.1,w.2.2.trans (congrArg Neg.neg ih.2)⟩

theorem align (hx : x∈S) (hy : y∈S) : ∃ σ : Perm K, ∀ i∈K, move σ x i = y i := by
  obtain ⟨i,hi⟩ := A.ne
  let J := letters S i
  have bij (z : Word I B) (h : z∈S) :
      ∃ e : K ≃ J, ∀ a : K, (e a).val = z a.val := by
    let g := fun a : K => (⟨z a.val,by
      change z a.val ∈ letters S i
      rw [←A.fills h hi];exact mem_image_of_mem _ a.property⟩ : J)
    have inj : Function.Injective g := fun a b eq =>
      Subtype.ext (A.distinct h a.property b.property (congrArg Subtype.val eq))
    have eq : Fintype.card K = Fintype.card J := by simp [J,A.full _ hi]
    exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,eq⟩),
      fun _ => rfl⟩
  obtain ⟨a,e⟩ := bij _ hx
  obtain ⟨b,g⟩ := bij _ hy
  refine ⟨b.trans a.symm,fun j hj => ?_⟩
  rw [move_in _ _ hj,Equiv.trans_apply,←e,a.apply_symm_apply,g]

theorem block_unique {σ τ : Perm K} (hx : x∈S)
    (e : ∀ i∈K, move σ x i = move τ x i) : σ=τ := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  apply A.distinct hx (σ i).property (τ i).property
  have h := e _ i.property
  rwa [move_in _ _ i.property,move_in _ _ i.property] at h

theorem recover (hx : x∈S) :
    ∀ y∈S, ∃ z∈pin S K x, ∃ σ : Perm K, move σ z = y := by
  intro y hy
  obtain ⟨τ,h⟩ := A.align hy hx
  exact ⟨move τ y,mem_pin.mpr ⟨(A.permute τ hy).1,h⟩,τ⁻¹,
    by rw [←move_mul,mul_inv_cancel,move_one]⟩

theorem alphabet (hx : x∈S) {i} (hi : i∉K) :
    letters (pin S K x) i = letters S i := by
  refine Finset.Subset.antisymm (image_mono _ (filter_subset _ _)) ?_
  intro b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,σ,rfl⟩ := A.recover hx _ hy
  exact mem_image.mpr ⟨z,hz,(move_out _ _ hi).symm⟩

end Block
end
end Multislice
