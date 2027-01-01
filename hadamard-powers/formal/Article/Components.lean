import Article.Diagonals

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

open SimpleGraph
def values (K : Mat I) (f : Component K→ℝ) : Vel I := fun i j => f (component K i j)
def encode (o : I) (K : Mat I) : (Component K→ℝ) →ₗ[ℝ] Vel I where
  toFun f := normalize o (values K f)
  map_add' f g := by ext i j;simp [normalize,adjust,values];ring
  map_smul' c f := by ext i j;simp [normalize,adjust,values];ring

omit [Fintype I] in
theorem values_ok (K : Mat I) (f : Component K→ℝ) : Parallel K (values K f) :=
  fun _ _ _ _ a => congrArg f (ConnectedComponent.sound a.reachable)

omit [Fintype I] in
theorem Parallel.descend (a : Parallel K X) : ∃ f : Component K→ℝ,values K f=X := by
  have k (i j : I×I) (r : (graph K).Reachable i j) : X i.1 i.2=X j.1 j.2 := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => rfl
    | tail _ h ih => exact ih.trans (a _ _ _ _ h)
  exact ⟨ConnectedComponent.lift (fun t => X t.1 t.2) (fun i j p _ => k i j ⟨p⟩),rfl⟩

theorem encode_range (a : Seed q 2 o K) (p : 0<q) (n : Fintype.card I=2*q) :
    Y∈LinearMap.range (encode o K) ↔ Tangent q o K Y := by
  rw [tangent_iff a p n]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨_,values_ok _ f,rfl⟩
  rintro ⟨X,u,rfl⟩
  obtain ⟨f,rfl⟩ := u.descend
  exact ⟨f,rfl⟩

theorem constant (h : Level X) (k : Level (rev X)) (z : normalize o X=0) :
    ∀ i j,X i j=X o o := by
  have d (i j) : X i j=X i o-X o o+X o j := by
    have y := congrFun (congrFun z i) j
    simp only [normalize,adjust,Pi.zero_apply] at y;linarith
  have p : (Fintype.card I:ℝ) ≠0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨o⟩).ne'
  have u (i) : X i o=X o o := by
    have e := h i o
    conv_lhs at e => arg 2;ext j;rw [d i j]
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (Fintype.card I:ℝ)*(X i o-X o o)=0 by linarith)).resolve_left p)
  have y (j) : X o j=X o o := by
    have e := k j o
    unfold rev at e
    conv_lhs at e => arg 2;ext i;rw [d i j,u,sub_self,zero_add]
    simp only [u,sum_const,card_univ,nsmul_eq_mul] at e
    exact mul_left_cancel₀ p e
  intro i j
  rw [d i j,u i,y j];ring

theorem kernel_encode (a : Seed q 2 o K) (p : 0<q) (n : Fintype.card I=2*q) :
    LinearMap.ker (encode o K)=Submodule.span ℝ {(fun _ : Component K => (1:ℝ))} := by
  ext f
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  constructor
  · intro z
    have b := values_ok K f
    have w := constant (b.level a) (b.flip.level (a.transpose p n le_rfl)) z
    refine ⟨values K f o o,?_⟩
    ext t
    induction t using ConnectedComponent.ind with
    | h v =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_one]
      exact (w v.1 v.2).symm
  rintro ⟨y,rfl⟩
  ext i j;simp [encode,values,normalize,adjust]

theorem seed_dimension (a : Seed q 2 o K) (p : 0<q) (n : Fintype.card I=2*q) :
    Module.finrank ℝ (LinearMap.range (encode o K)) + 1 = count K := by
  have : Fintype (Component K) := Fintype.ofFinite _
  have d := (encode o K).finrank_range_add_finrank_ker
  have b : (fun _ : Component K => (1:ℝ)) ≠ 0 := by
    intro k;have := congrFun k (component K o o);norm_num at this
  rw [kernel_encode a p n,finrank_span_singleton b,Module.finrank_pi] at d
  rw [count,Nat.card_eq_fintype_card];exact d
#print axioms seed_dimension

end
end PhasePowers
