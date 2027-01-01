import Article.Permutations

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1180000
variable {I P B G : Type} [Fintype I] [AddCommGroup G]

def supp (f : Word I B → G) [Fintype B] := univ.filter (fun x => f x ≠ 0)
def twists (σ : Perm I) (c : G) := (Perm.sign σ : ℤ) • c

def alt (b : I → P) (x : Word I B) (c : G) (y : Word I B) :=
  ∑ σ : young b, if y = x ∘ σ.val then twists σ.val c else 0

theorem twist_mul (σ τ : Perm I) (c : G) :
    twists (σ*τ) c = twists σ (twists τ c) := by
  rw [twists,twists,twists,map_mul,Units.val_mul,mul_smul]

theorem twist_swap {i j : I} (n : i≠j) (c : G) : twists (swap i j) c = -c := by
  simp [twists,Perm.sign_swap n]

theorem twist_ne (σ : Perm I) {c : G} (h : c≠0) : twists σ c ≠ 0 := by
  intro e
  have f := congrArg (twists σ⁻¹) e
  rw [←twist_mul,inv_mul_cancel] at f
  exact h (by simpa [twists] using f)

theorem content_perm (x : Word I B) (σ : Perm I) : content univ (x ∘ σ) = content univ x := by
  funext b
  exact Equiv.sum_comp σ (fun i => if x i=b then 1 else 0)

theorem table_perm (c : I → ℕ) (x : Word I B) (σ : Perm I)
    (h : ∀ i, c (σ i) = c i) : table univ c (x ∘ σ) = table univ c x := by
  funext u t
  have e := Equiv.sum_comp σ (fun i => if c i=u ∧ x i=t then 1 else 0)
  simp only [h] at e
  exact e

theorem alt_outside {b : I → P} {x y : Word I B} {c : G} (h : alt b x c y ≠ 0) :
    ∃ σ : young b, y = x ∘ σ.val := by
  by_contra! z
  exact h (sum_eq_zero fun i _ => ite_eq_right (z i))

theorem alt_content {b : I → P} {x y : Word I B} {c : G} (h : alt b x c y ≠ 0) :
    content univ y = content univ x := by
  obtain ⟨σ,rfl⟩ := alt_outside h
  exact content_perm _ _

theorem alt_doubled {b : I → P} {x : Word I B} {i j : I} (n : i≠j) (k : b i=b j)
    (e : x i=x j) (c : G) : alt b x c = 0 := by
  let s : young b := ⟨swap i j,swap_mem k⟩
  have g : x ∘ s.val = x := by
    funext t
    change x (swap i j t) = x t
    rw [Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> first | exact e | exact e.symm | rfl
  have ss : s*s=1 := Subtype.ext (swap_sq i j)
  have sn : s≠1 := fun h => swap_ne n (congrArg Subtype.val h)
  funext y
  change alt b x c y = 0
  unfold alt
  apply Finset.sum_involution (fun σ _ => s*σ)
  · intro σ _
    have h : x ∘ (s*σ).val = x ∘ σ.val := congrArg (· ∘ σ.val) g
    rw [h,Subgroup.coe_mul,twist_mul,show s.val=swap i j from rfl,twist_swap n]
    split <;> simp
  · intro σ _ _ eq;exact sn (mul_right_cancel (eq.trans (one_mul _).symm))
  · intro σ _;exact mem_univ _
  intro σ _;rw [←mul_assoc,ss,one_mul]

theorem alt_value [Fintype P] {b : I → P} {μ : P → ℕ} {x : Word I B}
    (ok : Placement univ x μ b) (c : G) (σ : young b) :
    alt b x c (x ∘ σ.val) = twists σ.val c := by
  have inj : Function.Injective (fun τ : young b => x ∘ τ.val) := by
    intro τ ρ e
    apply Subtype.ext
    apply Equiv.ext
    exact fun i => ok.inj _ (mem_univ _) _ (mem_univ _) ((stays _ _).trans (stays _ _).symm)
      (congrFun e i)
  unfold alt
  rw [sum_eq_single_of_mem σ (mem_univ _)]
  · simp
  intro τ _ ne
  exact ite_eq_right (fun e => ne (inj e.symm))

variable [Fintype B]

@[simp] theorem mem_supp {f : Word I B → G} {x} : x ∈ supp f ↔ f x ≠ 0 := by simp [supp]

theorem alt_weight [Fintype P] {b : I → P} {μ : P → ℕ} {x : Word I B}
    (ok : Placement univ x μ b) {c : G} (n : c≠0) :
    (supp (alt b x c)).card = price μ := by
  have e : supp (alt b x c) = univ.image (fun σ : young b => x ∘ σ.val) := by
    ext y
    rw [mem_supp,mem_image]
    constructor
    · intro h;obtain ⟨σ,hσ⟩ := alt_outside h;exact ⟨σ,mem_univ _,hσ.symm⟩
    rintro ⟨σ,_,rfl⟩
    rw [alt_value ok]
    exact twist_ne _ n
  rw [e,card_image_of_injective,card_univ,young_card (μ:=μ) ok.slots]
  intro σ τ h
  apply Subtype.ext;apply Equiv.ext
  exact fun i => ok.inj _ (mem_univ _) _ (mem_univ _) ((stays _ _).trans (stays _ _).symm)
    (congrFun h i)

end
end Multislice
