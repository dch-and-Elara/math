import ThreePoint.Pair
import ThreePoint.Triple
import TripleSum.Exclude
import TripleSum.Negative
import Zonal.Assembly
import Gaussian.PhysicalCode

namespace Journal.ThreePoint

open Journal.Packed.Poly Journal.Zonal Data

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem diagonal_normalization : P4 p1 p2 p3 p4 1 / 24 = (pAtOne : ℝ) := by
  norm_num [P4, ultra, p1, p2, p3, p4, pAtOne]

theorem strict_pair (u : ℝ) (hu : -1 ≤ u) (hu' : u ≤ 1/2) :
    B4 h0 h1 h2 h3 h4 u u 1 + P4 p1 p2 p3 p4 u +
      P4 p1 p2 p3 p4 1 / 24 + 23 * (shift : ℝ) < 0 := by
  have h := two_bound pp (bp X X (c 1)) a0 a1 pAtOne shift marginP errorP exact_pair u hu hu'
  rw [diagonal_normalization]
  simpa only [pp,bp,pForm_at,bForm_at,ev_X,ev_c,Int.cast_one] using h

theorem nonpositive_triple (u v w : ℝ)
    (hl : -1 ≤ u) (hh : u ≤ 1/2) (vl : -1 ≤ v) (vh : v ≤ 1/2)
    (wl : -1 ≤ w) (wh : w ≤ 1/2) (he : 0 ≤ 1+2*u*v*w-u^2-v^2-w^2) :
    B4 h0 h1 h2 h3 h4 u v w + B4 h0 h1 h2 h3 h4 v u w +
    B4 h0 h1 h2 h3 h4 u w v + B4 h0 h1 h2 h3 h4 w u v +
    B4 h0 h1 h2 h3 h4 v w u + B4 h0 h1 h2 h3 h4 w v u ≤ 6 * (shift : ℝ) := by
  have h := three_bound btr s0 s1 s2 s3 s4 shift marginT errorT exact_triple
    u v w hl hh vl vh wl wh he
  simpa only [btr,bp,bForm_at,ev_X,ev_Y,ev_Z] using h

/-- Exact three-point obstruction. The two finite polynomial identities use
kernel reduction, and no floating-point data enter the proof. -/
theorem no_twenty_five (x : Fin 25 → EuclideanSpace ℝ (Fin 4))
    (hu : ∀ i, ‖x i‖ = 1) (hd : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) : False :=
  TripleSum.exclude x hu hd (P4 p1 p2 p3 p4) (B4 h0 h1 h2 h3 h4) (shift : ℝ)
    (p_nonneg _ _ _ _ (by decide) (by decide) (by decide) (by decide) x hu)
    (b_nonneg_at _ _ _ _ _ x hu) strict_pair nonpositive_triple

end Journal.ThreePoint

namespace Journal.Gaussian

theorem no_twenty_five_unit :
    ¬ ∃ code : Fin 25 → EuclideanSpace ℝ (Fin 4), ClosedCode (Metric.sphere 0 1) 1 code := by
  rintro ⟨x,h⟩
  exact ThreePoint.no_twenty_five x (fun i => by simpa using h.1 i) (fun _ _ hij => h.2 hij)

theorem kissing_number_four :
    (∃ code : Fin 24 → EuclideanSpace ℝ (Fin 4), ClosedCode (Metric.sphere 0 1) 1 code) ∧
    ¬ ∃ code : Fin 25 → EuclideanSpace ℝ (Fin 4), ClosedCode (Metric.sphere 0 1) 1 code :=
  ⟨four_dimensional_closedCode_twenty_four,no_twenty_five_unit⟩

theorem physical_sphericalCodeNumber_four :
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀, sphericalCodeNumber 4 (signalRadius σ) = 24 :=
  physical_sphericalCodeNumber_four_of_no_twenty_five no_twenty_five_unit

#print axioms kissing_number_four
#print axioms physical_sphericalCodeNumber_four
end Journal.Gaussian
