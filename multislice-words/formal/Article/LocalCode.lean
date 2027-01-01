import Article.Necessity

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1190000

variable {I B P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]

def label (R : Finset I) (b : I → P) (i : I) : P ⊕ I := if i∈R then .inl (b i) else .inr i
def Fills (R : Finset I) (μ : P → ℕ) (b : I → P) :=
  ∀ p, (R.filter fun i => b i=p).card = μ p

def localCode (R : Finset I) (G : Type) [AddCommGroup G] (μ : P → ℕ) (ν : B → ℕ) :=
  AddSubgroup.closure {f : Word I B → G | ∃ (b : I → P) (x : Word I B) (c : G),
    Fills R μ b ∧ content univ x=ν ∧ f=alt (label R b) x c}

variable {R K : Finset I} {b : I → P} {μ : P → ℕ} {ν : B → ℕ}

omit [Fintype I] [Fintype P] in
theorem label_fixes (σ : young (label R b)) {i} (hi : i∉R) : σ.val i=i := by
  have e := stays σ i
  by_cases g : σ.val i∈R <;> simp [label,hi,g] at e
  exact e

omit [Fintype I] [Fintype P] in
theorem label_moves (σ : young (label R b)) {i} (hi : i∈R) :
    σ.val i∈R ∧ b (σ.val i)=b i := by
  have e := stays σ i
  by_cases g : σ.val i∈R <;> simp [label,hi,g] at e
  exact ⟨g,e⟩

attribute [-instance] instDecidableEqSum in
theorem label_count (h : Fills R μ b) : Fintype.card (young (label R b)) = price μ := by
  let m : P ⊕ I → ℕ := Sum.elim μ (fun i => if i∈R then 0 else 1)
  have g : Shape (label R b) m := by
    rintro (p|i)
    · refine (congrArg Finset.card ?_).trans (h p)
      ext j;rw [mem_filter,mem_filter]; by_cases k : j∈R <;> simp [label,k]
    by_cases k : i∈R
    · rw [show m (Sum.inr i)=0 from ite_eq_left k,card_eq_zero]
      ext j;rw [mem_filter];by_cases q : j∈R
      · simp [label,q]
      simp [label,q,show j≠i from fun u => q (u.symm ▸ k)]
    rw [show m (Sum.inr i)=1 from ite_eq_right k,card_eq_one]
    refine ⟨i,?_⟩
    ext j;rw [mem_filter];by_cases q : j∈R
    · simp [label,q,show j≠i from fun u => k (u ▸ q)]
    simp [label,q]
  rw [young_card g,price,Fintype.prod_sum_type]
  have e : ∏ i : I, (m (.inr i)).factorial = 1 := prod_eq_one (fun i _ =>
    by by_cases h : i∈R <;> simp [m,h])
  rw [e,mul_one];rfl

omit [Fintype P] in
theorem alt_congr {Q : Type} {b' : I → Q} (eq : young b = young b')
    (x : Word I B) (c : G) : alt b x c = alt b' x c := by
  let h := fun H : Subgroup (Perm I) => fun y : Word I B =>
    ∑ σ : H, if y = x ∘ σ.val then twists σ.val c else 0
  exact congrArg h eq

omit [Fintype P] in
theorem local_full : localCode (univ : Finset I) G μ ν = ACode I G μ ν := by
  have e (b : I → P) : young (label univ b) = young b := by
    ext σ
    change (∀ i, label univ b (σ i) = label univ b i) ↔ ∀ i, b (σ i) = b i
    simp [label]
  unfold localCode ACode
  simp_rw [alt_congr (e _)]
  rfl

end
end Multislice
