import Article.Global

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

def cone (q : ℕ) (o : I) (K : Mat I) : Set (Vel I) :=
  {X | X=0 ∨ ∃ R S,Admissible q o K R S ∧ X∈Submodule.span ℝ {mask R S}}

theorem cone_closed (q : ℕ) (o : I) (K : Mat I) : IsClosed (cone q o K) := by
  have e : cone q o K = {0} ∪
      ⋃ R : Finset I, ⋃ S : Finset I, ⋃ _ : Admissible q o K R S,
        (↑(Submodule.span ℝ {mask R S}) : Set (Vel I)) := by
    ext X;simp [cone]
  rw [e]
  exact isClosed_singleton.union (isClosed_iUnion_of_finite fun R =>
    isClosed_iUnion_of_finite fun S => isClosed_iUnion_of_finite fun _ =>
      (Submodule.span ℝ {mask R S}).isClosed_of_finiteDimensional)

omit [Fintype I] in
theorem monochrome (y : X∈cone q o K) {i j h l} (a : X i j≠0) (b : X h l≠0) :
    X i j=X h l := by
  rcases y with rfl|⟨R,S,t,m⟩
  · exact (a rfl).elim
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp m
  simp only [Pi.smul_apply,smul_eq_mul,mask] at a b ⊢
  split at a <;> split at b <;> simp_all

omit [Fintype I] in
theorem thin (V : Submodule ℝ (Vel I)) (h : (V:Set (Vel I))⊆cone q o K)
    {X : Vel I} (x : X∈V) (a : X i j≠0) : Module.finrank ℝ V ≤ 1 := by
  let L : V →ₗ[ℝ] ℝ := (LinearMap.proj j).comp ((LinearMap.proj i).comp V.subtype)
  have k : Function.Injective L := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro Y z
    have y : Y.val i j=0 := z
    apply Subtype.ext
    ext g l
    change Y.val g l=0
    by_contra m
    let c := 2*X i j/Y.val g l
    let W := X+c • Y.val
    have t : W∈cone q o K := h (V.add_mem x (V.smul_mem c Y.property))
    have b : W i j=X i j := by simp [W,y]
    have u : W g l=X g l + 2*X i j := by
      simp only [W,c,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ m]
    have d : X g l=0 ∨ X g l=X i j := by
      by_cases k : X g l=0
      · exact .inl k
      exact .inr (monochrome (h x) k a)
    have r : W g l≠0 := by rcases d with k|k <;> intro g <;> apply a <;> linarith
    have f := monochrome t (show W i j≠0 by rw [b];exact a) r
    rcases d with k|k <;> apply a <;> linarith
  simpa using LinearMap.finrank_le_finrank_of_injective k

theorem failure_vector (s : Seed q 2 o K) (p : 0<q) (n : Fintype.card I=2*q)
    (e : ¬Pass q o K) : ∃ X∈directions q o K,X∉cone q o K := by
  by_contra! h
  have z := formula s p n
  have k : directions q o K≠⊥ := by
    intro m
    have y := Submodule.finrank_eq_zero.mpr m
    exact e (Or.inl (by omega))
  obtain ⟨X,x,b⟩ := (Submodule.ne_bot_iff _).mp k
  obtain ⟨i,j,a⟩ : ∃ i j,X i j≠0 := by
    by_contra! u
    exact b (by ext i j;exact u i j)
  have t := thin (directions q o K) (q:=q) (o:=o) (K:=K)
    (fun W hW => h W hW) x a
  rcases h X x with y|⟨R,S,m,_⟩
  · contradiction
  have f : Module.finrank ℝ (directions q o K) ≠ 0 := mt Submodule.finrank_eq_zero.mp k
  exact e (Or.inr ⟨by omega,R,S,m⟩)

theorem test_vector (q : ℕ) (o : I) (K : Mat I) (a : 2≤q) (n : Fintype.card I=2*q) :
    ∃ X,Flat o X ∧ X∉cone q o K := by
  have y : 1<((univ : Finset I).erase o).card := by rw [card_erase_of_mem (mem_univ _),card_univ,n];omega
  obtain ⟨i,h,j,k,d⟩ := one_lt_card.mp y
  have u := (mem_erase.mp h).1
  have v := (mem_erase.mp k).1
  let X : Vel I := fun r s => if r=i ∧ s=i then 1 else if r=j ∧ s=j then 2 else 0
  have f : X i i=1 := by simp [X]
  have g : X j j=2 := by simp [X,d.symm]
  refine ⟨X,by simp [X,Flat,u.symm,v.symm],fun w => ?_⟩
  have z := monochrome w (show X i i≠0 by rw [f];norm_num) (show X j j≠0 by rw [g];norm_num)
  linarith

end
end PhasePowers
