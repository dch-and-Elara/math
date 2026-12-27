import Tower.PairingSupport
import Mathlib.RingTheory.Ideal.Operations

/-! Scheme-theoretic intersection with the graph of the cubic. The ideal identity
retains the multiplicity two in the half chart. -/
namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford
noncomputable section
set_option maxHeartbeats 1000000

variable {R : Type*} [CommRing R]

theorem graph_elimination (F H : R) :
    Ideal.span ({X^2-C F, X-C H} : Set R[X]) =
      Ideal.span ({C (H^2-F), X-C H} : Set R[X]) := by
  have eq : (X^2-C F : R[X]) = C (H^2-F) + (X+C H)*(X-C H) := by
    simp
    ring
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · rw [eq]
      apply Ideal.add_mem
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · apply Ideal.span_le.mpr
    intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · rw [eq_sub_of_add_eq eq.symm]
      apply Ideal.sub_mem
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The affine intersection is cut out by the source quadratic and the square
of the half quadratic, with the ordinate fixed by the graph. -/
theorem half_intersection (d a : ℚ) (F U W H : K[X]) (e m : K)
    (hd : algebraMap ℚ K d = -(algebraMap ℚ K a)*e^2)
    (hne : e*m ≠ 0)
    (hh : H^2 + C (algebraMap ℚ K a)*F = C (m^2)*U*W^2) :
    Ideal.span ({X^2-C (C (algebraMap ℚ K d)*F), X-C (C e*H)} : Set K[X][X]) =
      Ideal.span ({C (U*W^2), X-C (C e*H)} : Set K[X][X]) := by
  rw [graph_elimination]
  have eq : (C e*H)^2 - C (algebraMap ℚ K d)*F = C ((e*m)^2)*(U*W^2) := by
    rw [hd]
    simp only [map_mul,map_neg,map_pow] at hh ⊢
    linear_combination (C e)^2*hh
  have hu : IsUnit (C (C ((e*m)^2)) : K[X][X]) :=
    ((isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hne)).map C).map C
  rw [eq,map_mul,Ideal.span_insert,Ideal.span_singleton_mul_left_unit hu,
    ← Ideal.span_insert]

omit [Algebra ℚ K] in
/-- In the infinity chart, t=1/x and s=y/x³ yield a simple factor t. -/
theorem infinity_chart (d x y t s : K) (hxt : x*t = 1)
    (hs : s = y*t^3)
    (hy : y^2 = d*(x^5-60*x^4+798*x^3-3852*x^2+297*x)) :
    s^2 = d*t*(1-60*t+798*t^2-3852*t^3+297*t^4) := by
  have hx : x ≠ 0 := by intro he; simp [he] at hxt
  have ht : t = 1/x := (eq_div_iff hx).2 (by rw [mul_comm,hxt])
  rw [hs,show (y*t^3)^2 = y^2 * t^6 by ring,hy,ht]
  field_simp

#print axioms graph_elimination
#print axioms half_intersection
#print axioms infinity_chart
end
end Seven.Tower.Pairing
