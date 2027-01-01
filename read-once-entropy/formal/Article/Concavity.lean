import Article.Scalar

namespace ReadOnce
open Real Set
noncomputable section
set_option maxHeartbeats 730000

def curvature (x : ℝ) := 2 * log (1-(1/x)^2)

theorem log_parts {x : ℝ} (hx : 1 < x) :
    log (1-(1/x)^2) = log (x+1) + log (x-1) - 2*log x := by
  have a : 0 < x-1 := by linarith
  have b : 0 < x := by linarith
  rw [show 1-(1/x)^2 = (x+1)*(x-1)/x^2 by field_simp;ring,
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) a.ne',Real.log_pow]
  norm_num

theorem deriv_D {x : ℝ} (hx : 1 < x) : HasDerivAt D (curvature x) x := by
  have h {z : ℝ} (hz : 0 < z) : HasDerivAt L (log z + 1) z := Real.hasDerivAt_mul_log hz.ne'
  have a := (h (show 0 < x+1 by linarith)).comp x ((hasDerivAt_id' x).add_const 1)
  have b := (h (show 0 < x-1 by linarith)).comp x ((hasDerivAt_id' x).sub_const 1)
  have c := (h (show 0 < x by linarith)).const_mul 2
  convert ((a.add b).sub c).const_mul 2 using 1
  · rfl
  rw [curvature,log_parts hx]
  ring

theorem decreasing : AntitoneOn D (Ici 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=curvature) (convex_Ici _) cont_D.continuousOn
  · rw [interior_Ici];exact fun _ h => (deriv_D h).hasDerivWithinAt
  rw [interior_Ici]
  intro x hx
  have xp : 1 < x := hx
  have h : 0 < 1/x := by exact one_div_pos.mpr (by linarith)
  have l : 1/x < 1 := (div_lt_one (by linarith)).mpr xp
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ)≤2)
    (Real.log_nonpos (by nlinarith) (by nlinarith))

theorem tangent {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) :
    G y - G x ≤ D x * (y-x) := by
  rcases h.eq_or_lt with rfl|l
  · simp
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope G D l cont_G.continuousOn (fun z _ => deriv_G z)
  have e := decreasing (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hz.1.le)) hz.1.le
  rw [he] at e
  exact (div_le_iff₀ (sub_pos.mpr l)).mp e

theorem G_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : G x ≤ G y :=
  increasing.monotoneOn (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans h)) h

end
end ReadOnce
