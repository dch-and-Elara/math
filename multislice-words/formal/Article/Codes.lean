import Article.Alternant

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable (I : Type) {B P : Type} (G : Type) [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    (μ : P → ℕ) (ν : B → ℕ)

def CCode : AddSubgroup (Word I B → G) where
  carrier := {f | (∀ x, f x≠0 → content univ x=ν) ∧ Checks univ μ univ f}
  zero_mem' := ⟨by simp,fun _ _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨a,b⟩ ⟨u,v⟩
    constructor
    · intro x n
      by_cases e : f x=0
      · exact u x fun h => n (by simp [e,h])
      exact a x e
    intro c h x
    simp only [Pi.add_apply,sum_add_distrib,b _ h _,v _ h _,zero_add]
  neg_mem' := by
    rintro f ⟨a,b⟩
    exact ⟨fun x hx => a _ (neg_ne_zero.mp hx),fun c h x => by
      simp only [Pi.neg_apply,sum_neg_distrib,b _ h _,neg_zero]⟩

def ACode : AddSubgroup (Word I B → G) :=
  AddSubgroup.closure {f | ∃ (b : I → P) (x : Word I B) (g : G),
    Shape b μ ∧ content univ x=ν ∧ f=alt b x g}

def BCode : AddSubgroup (Word I B → G) :=
  AddSubgroup.closure {f | ∃ (z : Word I B → ℤ) (n : ℤ) (g : G),
    n ≠ 0 ∧ n • z ∈ ACode I ℤ μ ν ∧ f = fun x => z x • g}

variable {I G μ ν}
omit [Fintype P] in
theorem alt_sum (b : I → P) (x : Word I B) (v : G)
    (H : Word I B → Prop) [DecidablePred H] :
    ∑ y : Word I B with H y, alt b x v y =
      ∑ σ : young b, if H (x ∘ σ.val) then twists σ.val v else 0 := by
  unfold alt
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp [sum_ite_eq']

theorem alt_check {b : I → P} (shape : Shape b μ)
    (x : Word I B) (v : G) : Checks univ μ univ (alt b x v) := by
  intro c h y
  obtain ⟨i,j,n,e,t⟩ := no_collision shape h
  let s : young b := ⟨swap i j,swap_mem e⟩
  have ss : s*s=1 := Subtype.ext (swap_sq i j)
  have sn : s≠1 := fun h => swap_ne n (congrArg Subtype.val h)
  rw [alt_sum]
  apply Finset.sum_involution (fun σ _ => σ*s)
  · intro σ _
    have r : table univ c (x ∘ (σ*s).val) = table univ c (x ∘ σ.val) :=
      table_perm c (x ∘ σ.val) s.val (swap_mem t : swap i j ∈ young c)
    rw [r,Subgroup.coe_mul,twist_mul,show s.val=swap i j from rfl,twist_swap n,
      show twists σ.val (-v) = -twists σ.val v by simp [twists]]
    split <;> simp
  · intro σ _ _ eq;exact sn (mul_left_cancel (eq.trans (mul_one _).symm))
  · intro σ _;exact mem_univ _
  intro σ _;rw [mul_assoc,ss,mul_one]

omit [Fintype P] [Fintype B] in
theorem alt_mem {b : I → P} (shape : Shape b μ) {x : Word I B} (cx : content univ x = ν)
    (g : G) : alt b x g ∈ ACode I G μ ν := AddSubgroup.subset_closure ⟨b,x,g,shape,cx,rfl⟩

theorem a_to_c : ACode I G μ ν ≤ CCode I G μ ν := by
  apply (AddSubgroup.closure_le ..).mpr
  rintro _ ⟨b,x,g,s,k,rfl⟩
  exact ⟨fun _ h => (alt_content h).trans k,alt_check s x g⟩

omit [Fintype B] [Fintype P] in
theorem a_to_b : ACode I G μ ν ≤ BCode I G μ ν := by
  apply (AddSubgroup.closure_le ..).mpr
  rintro _ ⟨b,x,g,s,k,rfl⟩
  refine AddSubgroup.subset_closure ⟨alt b x (1:ℤ),1,g,one_ne_zero,by rw [one_smul];exact alt_mem s k _,?_⟩
  funext y
  rw [alt,alt,Finset.sum_smul]
  apply sum_congr rfl
  intro σ _
  simp [twists,ite_smul]

theorem b_to_c : BCode I G μ ν ≤ CCode I G μ ν := by
  apply (AddSubgroup.closure_le ..).mpr
  rintro _ ⟨z,n,g,nn,hz,rfl⟩
  have h : n • z ∈ CCode I ℤ μ ν := a_to_c hz
  constructor
  · intro x k
    apply h.1
    exact mul_ne_zero nn (show z x ≠ 0 from fun e => k (by simp [e]))
  intro c d x
  have e := h.2 c d x
  simp only [Pi.smul_apply,smul_eq_mul,←mul_sum] at e
  rw [←sum_smul,(mul_eq_zero.mp e).resolve_left nn,zero_smul]

#print axioms b_to_c
end
end Multislice
