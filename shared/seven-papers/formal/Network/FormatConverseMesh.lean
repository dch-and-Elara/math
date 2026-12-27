import Network.FormatLower

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal

/-- Parameters for slowly narrowing the exclusion strips at finer dyadic
    resolutions. Their extra wire cost is logarithmic in the depth. -/
noncomputable def formatConverseMesh (n : ℕ) (L : NNReal) : ℝ :=
  ((2 : ℝ)^n)⁻¹ / (2 * ((n : ℝ)+1)^2) / (2*((L : ℝ)+1))

theorem format_mesh_wire_bound {R : ℝ} (hR : 0 ≤ R) (L : NNReal) {C : ℕ}
    (hC : 8*R*((L : ℝ)+1)+3 ≤ C) (n : ℕ) :
    Nat.clog 2 (2*⌈R/formatConverseMesh n L⌉₊+1) ≤
      n + 2*Nat.clog 2 (n+1) + Nat.clog 2 C := by
  have hη : 0 < formatConverseMesh n L := by unfold formatConverseMesh; positivity
  have h₁ : ((2*⌈R/formatConverseMesh n L⌉₊+1 : ℕ) : ℝ) ≤
      (C : ℝ)*(2 : ℝ)^n*((n : ℝ)+1)^2 := by
    have he := (Nat.ceil_lt_add_one (div_nonneg hR hη.le)).le
    have hcalc : R / formatConverseMesh n L = 4*R*((L : ℝ)+1)*(2 : ℝ)^n*((n : ℝ)+1)^2 := by
      unfold formatConverseMesh
      field_simp
      ring
    push_cast
    have hp : 1 ≤ (2 : ℝ)^n * ((n : ℝ)+1)^2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        nlinarith)
    have h := mul_le_mul_of_nonneg_right hC (show 0 ≤ (2 : ℝ)^n*((n : ℝ)+1)^2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 3)
    have he' : 2 * (↑⌈R / formatConverseMesh n L⌉₊ : ℝ) + 1 ≤
        8 * R * ((L : ℝ)+1) * (2 : ℝ)^n * ((n : ℝ)+1)^2 + 3 := by
      linarith only [he, hcalc]
    exact he'.trans (by linarith only [h₃, h])
  have hnat : 2*⌈R/formatConverseMesh n L⌉₊+1 ≤ C*2^n*(n+1)^2 := by exact_mod_cast h₁
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  apply hnat.trans
  calc
    _ ≤ (2^Nat.clog 2 C)*2^n*(2^Nat.clog 2 (n+1))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) C))
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 2)
    _ = _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

theorem format_mesh_overhead_negligible (C : ℕ) :
    Tendsto (fun n : ℕ =>
      ((n + 2*Nat.clog 2 (n+1)+Nat.clog 2 C : ℕ) : ℝ)/(n+1)) atTop (𝓝 1) := by
  have hN : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hC := hN.const_div_atTop (Nat.clog 2 C : ℝ)
  have hmain := hN.const_div_atTop (1 : ℝ)
  have hratio : Tendsto (fun n : ℕ => (n : ℝ)/(n+1)) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hmain
    simp only [sub_zero] at ht
    apply ht.congr
    intro n
    push_cast
    have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
    field_simp
    ring
  have ho := ((format_header_negligible 1).const_mul (2:ℝ)).mul hratio
  have ht := (hratio.add ho).add hC
  simp only [mul_zero, zero_mul, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < (n : ℝ)+1 := by positivity
  simp only [Nat.mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

#print axioms Network.format_mesh_wire_bound
#print axioms Network.format_mesh_overhead_negligible

end Network
