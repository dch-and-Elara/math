import Article.Gram

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

structure Snap (q : ℕ) (t : ℝ) (o : I) (H K : Mat I) : Prop where
  torus : Torus o K
  powers : ∀ i j,K i j^q=1
  close : ∀ i j, q*‖H i j-K i j‖ ≤ t

omit [Fintype I] in
theorem Snap.unique {t : ℝ} (a : Snap q t o H K) (p : 0<q) (u : t<2)
    (i j : I) (h : z^q=1) (b : z≠K i j) : ‖H i j-K i j‖<‖H i j-z‖ := by
  have m := spacing p (root_unit p On.one h) (a.torus.on i j)
    (h.trans (a.powers i j).symm) b
  have k := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub z (H i j) (K i j))
    (Nat.cast_nonneg (α:=ℝ) q)
  rw [norm_sub_rev z (H i j)] at k
  by_contra! w
  linarith [a.close i j,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) q)]

omit [Fintype I] in
theorem snap_exists {t : ℝ} (p : 0<q) (a : Torus o H) (b : ∀ i j,‖H i j^q-1‖ ≤ t) :
    ∃ K,Snap q (2*t) o H K := by
  choose K u m using fun i j => nearest p (a.on i j) On.one
  have g (i j) (h : H i j=1) : K i j=1 := by
    have w := m i j
    rw [h,one_pow,sub_self,norm_zero,mul_zero] at w
    have f := nonpos_of_mul_nonpos_right w (by positivity)
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp f)).symm
  exact ⟨K,⟨⟨fun i j => root_unit p On.one (u i j),fun j => g _ _ (a.row j),
    fun i => g _ _ (a.col i)⟩,u,fun i j => (m i j).trans (by linarith [b i j])⟩⟩

omit [Fintype I] in
theorem Snap.ratios {t : ℝ} (d : Torus o H) (a : Snap q t o H K) (i h j) :
    q*‖quot (H i) (H h) j-quot (K i) (K h) j‖≤2*t := by
  have b := div_close (z:=H i j) (d.on h j) (a.torus.on i j) (a.torus.on h j)
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) q)).trans
    (by linarith [a.close i j,a.close h j])

omit [Fintype I] in
theorem Uniform.reverse {x y : I→ℂ} (a : Uniform q m S (quot x y)) :
    Uniform q m S (quot y x) := by
  have e (i) : quot y x i=(quot x y i)⁻¹ := by rw [quot,quot,inv_div]
  simp only [Uniform,e]
  refine ⟨fun i hi => by rw [inv_pow,a.1 _ hi,inv_one],?_⟩
  intro z h
  simp only [inv_eq_iff_eq_inv]
  exact a.2 _ (by rw [inv_pow,h,inv_one])

theorem Uniform.merge {v : I→ℂ} (a : Uniform q 1 S v) (b : Uniform q 1 (univ \ S) v) :
    Uniform q 2 univ v := by
  have t (i) (_ : i∈univ) : v i^q=1 := by
    by_cases u : i∈S
    · exact a.1 _ u
    exact b.1 i (mem_sdiff.mpr ⟨mem_univ _,u⟩)
  refine ⟨t,?_⟩
  intro z h
  have y : (univ \ S).filter (fun i => v i=z) =
      univ.filter (fun i => v i=z) \ S.filter (fun i => v i=z) := by ext;simp;tauto
  have k := b.2 z h
  rw [y,card_sdiff_of_subset (filter_subset_filter _ (subset_univ _)),a.2 z h] at k
  omega

end
end PhasePowers
