import Extension
import Mathlib.FieldTheory.Finite.GaloisField

open Module Matrix Wild
noncomputable section

namespace DeterminantExample
abbrev K := ZMod 2
variable {L : Type*} [Field L] [Algebra K L]
def sqr (L : Type*) [Field L] [Algebra K L] : L →ₗ[K] L :=
  (FiniteField.frobeniusAlgHom K L).toLinearMap

@[simp] theorem sqr_eval (x : L) : sqr L x = x^2 := by
  change x ^ Fintype.card K = _
  rw [ZMod.card]

def column (L : Type*) [Field L] [Algebra K L] : L →ₗ[K] (Fin 2 → L) :=
  LinearMap.pi ![LinearMap.id, sqr L]

def graph (L : Type*) [Field L] [Algebra K L] := LinearMap.range (column L)

@[simp] theorem co0 (x : L) : column L x 0 = x := rfl
@[simp] theorem co1 (x : L) : column L x 1 = x ^ 2 := sqr_eval x

theorem visible [Fintype L] (h : Fintype.card L = 4) (x : L) :
    (∃ v ∈ graph L, v 0 = x) ∧ (∃ v ∈ graph L, v 1 = x) := by
  have hx := FiniteField.pow_card x
  rw [h] at hx
  refine ⟨⟨column L x, LinearMap.mem_range_self _ _, rfl⟩,
    ⟨column L (x^2), LinearMap.mem_range_self _ _, ?_⟩⟩
  rw [co1, ← pow_mul]
  exact hx

omit [Algebra K L] in
theorem fixed (x : L) (hx : x ^ 2 = x) : x = 0 ∨ x = 1 := by
  rw [sq] at hx
  exact mul_eq_zero.mp (show x * (x-1) = 0 by rw [mul_sub, mul_one, hx, sub_self]) |>.imp_right sub_eq_zero.mp

theorem det01 (x y : L) :
    Wild.det ![column L x, column L y] = x*y^2-y*x^2 := by
  simp [Wild.det, Matrix.det_fin_two, mul_comm]

theorem fixed_det [Fintype L] (h : Fintype.card L = 4) (x y : L) :
    (x*y^2-y*x^2)^2 = x*y^2-y*x^2 := by
  have pow (t : L) : (t^2)^2=t := by
    have ht := FiniteField.pow_card t
    rw [h] at ht
    rw [← pow_mul]
    exact ht
  have neg (z : L) : -z = z := by
    have hh : (2 : L) = 0 := by
      have hp := congrArg (algebraMap K L) (show (2 : K) = 0 by decide)
      rw [map_ofNat, map_zero] at hp
      exact hp
    exact neg_eq_of_add_eq_zero_left (by rw [← two_mul, hh, zero_mul])
  have H := map_sub (FiniteField.frobeniusAlgHom K L) (x*y^2) (y*x^2)
  change (x*y^2-y*x^2)^Fintype.card K = (x*y^2)^Fintype.card K - (y*x^2)^Fintype.card K at H
  rw [ZMod.card] at H
  rw [H, mul_pow, mul_pow, pow, pow, sub_eq_add_neg, neg, sub_eq_add_neg, neg]
  ring


theorem exactly (x : L) (h : x^2 = x) : x ∈ Submodule.span K {(1:L)} := by
  rcases fixed x h with rfl|rfl
  · exact Submodule.zero_mem _
  · exact Submodule.subset_span (Set.mem_singleton 1)

variable [Fintype L]

theorem detSpace (h : Fintype.card L = 4) :
    determinants (graph L) = Submodule.span K {(1:L)} := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,hx⟩ := (z 0).property
    obtain ⟨y,hy⟩ := (z 1).property
    have ez : (fun i => (z i).val) = ![column L x, column L y] := by
      funext i
      fin_cases i
      · exact hx.symm
      · exact hy.symm
    dsimp only
    rw [ez, det01]
    exact exactly _ (fixed_det h x y)
  · apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    have notall : ¬ ∀ x : L, x^2 = x := by
      intro he
      have hs : (Finset.univ : Finset L) ⊆ {0,1} := by
        intro x _
        simpa using fixed x (he x)
      have hh := Finset.card_le_card hs
      simp [h] at hh
    push Not at notall
    obtain ⟨x,hx⟩ := notall
    let z : Fin 2 → graph L := fun i => ⟨column L (![1,x] i), LinearMap.mem_range_self _ _⟩
    apply Submodule.subset_span
    refine ⟨z,?_⟩
    have ez : (fun i => (z i).val) = ![column L 1, column L x] := by
      funext i
      fin_cases i <;> rfl
    dsimp only
    rw [ez,det01]
    exact (fixed _ (fixed_det h 1 x)).resolve_left (by simpa [sub_eq_zero] using hx)

theorem dimensions (h : Fintype.card L = 4) :
    finrank K (graph L) = 2 ∧ finrank K (determinants (graph L)) = 1 := by
  constructor
  · have inj : Function.Injective (column L) := fun x y hh => congrFun hh 0
    rw [graph,LinearMap.finrank_range_of_inj inj]
    have hc := Module.card_eq_pow_finrank (K := K) (V := L)
    rw [h,ZMod.card] at hc
    exact Nat.pow_right_injective (by decide : 1 < 2) (show 2 ^ finrank K L = 2 ^ 2 from hc.symm)
  · rw [detSpace h]
    exact finrank_span_singleton (one_ne_zero : (1:L) ≠ 0)

omit [Fintype L] in
theorem independent_coordinates :
    determinants (⊤ : Submodule K (Fin 2 → L)) = ⊤ := by
  refine top_unique ?_
  intro x _
  apply Submodule.subset_span
  refine ⟨fun i => ⟨(![![x,0], ![0,1]] : Fin 2 → Fin 2 → L) i, Submodule.mem_top⟩, ?_⟩
  simp [Wild.det, Matrix.det_fin_two]

theorem exact_scalar_field (h : Fintype.card L = 4) (a : L) :
    a ∈ Wild.scalars L (determinants (graph L)) ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro ha
    have hx : (1:L) ∈ determinants (graph L) := by
      rw [detSpace h]
      exact Submodule.subset_span (Set.mem_singleton 1)
    have hm := Wild.acts (x := (1:L)) ha hx
    rw [smul_eq_mul, mul_one,detSpace h,Submodule.mem_span_singleton] at hm
    obtain ⟨b,rfl⟩ := hm
    have hb : b = 0 ∨ b = 1 := (by decide : ∀ k : K, k = 0 ∨ k = 1) b
    rcases hb with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact zero_mem _
    · exact one_mem _

theorem four :
    finrank K (graph (GaloisField 2 2)) = 2 ∧
    finrank K (determinants (graph (GaloisField 2 2))) = 1 := by
  let := Fintype.ofFinite (GaloisField 2 2)
  exact dimensions (by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; decide)

#print axioms dimensions
#print axioms visible
#print axioms independent_coordinates
#print axioms exact_scalar_field
#print axioms four
end DeterminantExample
