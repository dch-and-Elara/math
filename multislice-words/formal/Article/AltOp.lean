import Article.ProductPerm

namespace Multislice
open Equiv Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1070000
variable {I B P G : Type} [Fintype I] [AddCommGroup G] {K R : Finset I}
    {b : I → P} {μ : P → ℕ} {ν : B → ℕ} {a : P}

def altOp (K : Finset I) : (Word I B → G) →+ (Word I B → G) where
  toFun f y := ∑ σ : Perm K, twists (embedPerm K σ) (f (move σ⁻¹ y))
  map_zero' := by ext;simp [twists]
  map_add' f g := by ext;simp [twists,smul_add,sum_add_distrib]

theorem apply_op (K : Finset I) (f : Word I B → G) (y : Word I B) :
    altOp K f y = ∑ σ : Perm K, twists (embedPerm K σ) (f (move σ⁻¹ y)) := rfl

theorem twist_embed (σ : Perm K) (c : G) :
    twists (embedPerm K σ) c = twists σ c := by
  have eq : Perm.sign (embedPerm K σ) = Perm.sign σ := Perm.sign_ofSubtype σ
  unfold twists
  congr 2
  convert eq using 2; congr 1; exact Subsingleton.elim _ _

omit [Fintype I] in
theorem cancel_move (σ : Perm K) (y z : Word I B) : move σ⁻¹ y=z ↔ y=move σ z := by
  constructor
  · intro e;rw [←e,←move_mul,inv_mul_cancel,move_one]
  intro e;rw [e,←move_mul,mul_inv_cancel,move_one]

variable [Fintype P]
theorem altOp_alt (inc : K⊆R) (len : K.card=μ a) (ok : Fills (R \ K) (remove μ a) b)
    (x : Word I B) (c : G) :
    altOp K (alt (label (R \ K) b) x c) = alt (label R (extend K a b)) x c := by
  let e := Equiv.ofBijective _ (product_perms inc len ok)
  funext y
  rw [apply_op,alt,←Equiv.sum_comp e,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro σ _
  unfold alt
  change (Perm.sign (embedPerm K σ):ℤ) • _ = _
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro τ _
  have h : (e (σ,τ)).val = τ.val * embedPerm K σ := rfl
  rw [h,twist_mul]
  simp only [cancel_move]
  change _ = if y = move σ (x ∘ τ.val) then _ else _
  split
  · unfold twists;rw [smul_comm]
  exact smul_zero _

theorem add_block (inc : K⊆R) (len : K.card=μ a) {g : Word I B → G}
    (h : g∈localCode (R \ K) G (remove μ a) ν) :
    altOp K g ∈ localCode R G μ ν := by
  have l : localCode (R \ K) G (remove μ a) ν ≤ (localCode R G μ ν).comap (altOp K) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨b,x,c,w,k,rfl⟩
    exact AddSubgroup.subset_closure ⟨extend K a b,x,c,extend_fills inc len w,k,altOp_alt inc len w x c⟩
  exact l h

#print axioms add_block
end
end Multislice
