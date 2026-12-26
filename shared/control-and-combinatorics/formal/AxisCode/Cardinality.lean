import Gaussian.CodeCardinality
import Planar.Code
import Mathlib.Logic.Equiv.Fin.Basic

namespace Journal.AxisCode

open Gaussian
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

noncomputable section

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Append a last coordinate while keeping every existing coordinate. -/
def appendCoordinate {d : ℕ} (x : Vec d) (s : ℝ) : Vec (d+1) :=
  WithLp.toLp 2 (Fin.snoc (fun i => x i) s)

@[simp] theorem appendCoordinate_castSucc {d : ℕ} (x : Vec d) (s : ℝ) (i : Fin d) :
    appendCoordinate x s i.castSucc = x i := by
  change Fin.snoc (α := fun _ : Fin (d+1) => ℝ) (fun j => x j) s i.castSucc = x i
  rw [Fin.snoc_castSucc]

@[simp] theorem appendCoordinate_last {d : ℕ} (x : Vec d) (s : ℝ) :
    appendCoordinate x s (Fin.last d) = s := by
  change Fin.snoc (α := fun _ : Fin (d+1) => ℝ) (fun j => x j) s (Fin.last d) = s
  rw [Fin.snoc_last]

theorem appendCoordinate_norm_sq {d : ℕ} (x : Vec d) (s : ℝ) :
    ‖appendCoordinate x s‖^2 = ‖x‖^2 + s^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [appendCoordinate_castSucc, appendCoordinate_last]

theorem appendCoordinate_dist_sq {d : ℕ} (x y : Vec d) (s t : ℝ) :
    dist (appendCoordinate x s) (appendCoordinate y t)^2 =
      dist x y^2 + (s-t)^2 := by
  have h : appendCoordinate x s - appendCoordinate y t = appendCoordinate (x-y) (s-t) := by
    ext i
    induction i using Fin.lastCases with
    | last => simp [PiLp.sub_apply]
    | cast i => simp [PiLp.sub_apply]
  rw [dist_eq_norm, dist_eq_norm, h, appendCoordinate_norm_sq]

private theorem mem_sphere_of_norm_sq {d : ℕ} {x : Vec d} {a : ℝ} (ha : 0 ≤ a)
    (h : ‖x‖^2 = a^2) : x ∈ Metric.sphere 0 a := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) ha).mp h.le)
    ((sq_le_sq₀ ha (norm_nonneg _)).mp h.ge)

private theorem two_le_dist_of_sq {d : ℕ} {x y : Vec d} (h : 4 ≤ dist x y ^ 2) :
    2 ≤ dist x y := (sq_le_sq₀ (by norm_num) dist_nonneg).mp (by norm_num; exact h)

private theorem four_le_dist_sq {d : ℕ} {x y : Vec d} (h : 2 ≤ dist x y) :
    4 ≤ dist x y ^ 2 := by
  simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 2

private def poleCoordinate (a : ℝ) (i : Fin 2) : ℝ := if i = 0 then a else -a

private theorem poleCoordinate_sq (a : ℝ) (i : Fin 2) :
    poleCoordinate a i ^ 2 = a^2 := by
  unfold poleCoordinate
  split_ifs <;> simp

private theorem poleCoordinate_sub_sq (a : ℝ) {i j : Fin 2} (hij : i ≠ j) :
    (poleCoordinate a i - poleCoordinate a j)^2 = (2*a)^2 := by
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    norm_num [poleCoordinate]
    ring

/-- The two polar points perpendicular to the old coordinate hyperplane. -/
def lastAxisPair (d : ℕ) (a : ℝ) (i : Fin 2) : Vec (d+1) :=
  appendCoordinate 0 (poleCoordinate a i)

theorem lastAxisPair_mem (d : ℕ) {a : ℝ} (ha : 0 ≤ a) (i : Fin 2) :
    lastAxisPair d a i ∈ Metric.sphere 0 a := by
  apply mem_sphere_of_norm_sq ha
  rw [lastAxisPair, appendCoordinate_norm_sq, poleCoordinate_sq]
  simp

theorem lastAxisPair_separation (d : ℕ) {a : ℝ} (ha : 1 ≤ a) {i j : Fin 2}
    (hij : i ≠ j) : 2 ≤ dist (lastAxisPair d a i) (lastAxisPair d a j) := by
  apply two_le_dist_of_sq
  rw [lastAxisPair, lastAxisPair, appendCoordinate_dist_sq, poleCoordinate_sub_sq a hij,
    dist_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  have h : (2 : ℝ)^2 ≤ (2*a)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  norm_num at h
  exact h

private theorem line_norm (x : Vec 1) : ‖x‖ = |x 0| := by
  have h : ‖x‖^2 = |x 0|^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp h.le)
    ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp h.ge)

private theorem sphere_line_eq_axis {a : ℝ} {x : Vec 1} (hx : x ∈ Metric.sphere 0 a) :
    ∃ i : Fin 2, x = lastAxisPair 0 a i := by
  have hn : |x 0| = a := by
    have h := Metric.mem_sphere.mp hx
    rwa [dist_zero_right, line_norm] at h
  by_cases hsign : 0 ≤ x 0
  · refine ⟨0, ?_⟩
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    change x 0 = appendCoordinate (0 : Vec 0) (poleCoordinate a 0) (Fin.last 0)
    rw [appendCoordinate_last, poleCoordinate, ite_eq_left (by rfl)]
    simpa only [abs_of_nonneg hsign] using hn
  · refine ⟨1, ?_⟩
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    change x 0 = appendCoordinate (0 : Vec 0) (poleCoordinate a 1) (Fin.last 0)
    rw [appendCoordinate_last, poleCoordinate, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rw [abs_of_nonpos (le_of_not_ge hsign)] at hn
    linarith

/-- The sphere in one dimension contains just the two antipodes, and their
separation suffices at every radius at least one. -/
theorem sphericalCodeNumber_one {a : ℝ} (ha : 1 ≤ a) : sphericalCodeNumber 1 a = 2 := by
  have ha₀ := zero_le_one.trans ha
  apply le_antisymm
  · obtain ⟨f, hf⟩ := (sphericalCodeNumber_spec 1 a).1
    choose label hlabel using fun i => sphere_line_eq_axis (hf.1 i)
    have hinj : Function.Injective label := by
      intro i j hij
      by_contra hne
      have hh := hf.2 hne
      rw [hlabel i, hlabel j, hij, dist_self] at hh
      norm_num at hh
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective label hinj
  · exact (sphericalCodeNumber_spec 1 a).2
      ⟨lastAxisPair_mem 0 ha₀, by intro i j hij; exact lastAxisPair_separation 0 ha hij⟩

/-- Embed a closed code in the old hyperplane and add the north and south
poles of the new coordinate. The old distances are exactly preserved. -/
theorem extend_code_add_two {d n : ℕ} {a : ℝ} (ha : 2 ≤ a)
    {code : Fin n → Vec d} (hcode : ClosedCode (Metric.sphere 0 a) 2 code) :
    ∃ g : Fin (n+2) → Vec (d+1), ClosedCode (Metric.sphere 0 a) 2 g := by
  let f : Fin n ⊕ Fin 2 → Vec (d+1) :=
    Sum.elim (fun i => appendCoordinate (code i) 0) (lastAxisPair d a)
  have ha₁ : 1 ≤ a := (by norm_num : (1 : ℝ) ≤ 2).trans ha
  have ha₀ : 0 ≤ a := zero_le_one.trans ha₁
  have hn (i : Fin n) : ‖code i‖ = a := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hcode.1 i)
  have hmem (i : Fin n ⊕ Fin 2) : f i ∈ Metric.sphere 0 a := by
    cases i with
    | inl i =>
      change appendCoordinate (code i) 0 ∈ Metric.sphere 0 a
      apply mem_sphere_of_norm_sq ha₀
      simp [appendCoordinate_norm_sq, hn]
    | inr i => exact lastAxisPair_mem d ha₀ i
  have hmixed (i : Fin n) (j : Fin 2) :
      2 ≤ dist (appendCoordinate (code i) 0) (lastAxisPair d a j) := by
    apply two_le_dist_of_sq
    rw [lastAxisPair, appendCoordinate_dist_sq, dist_zero_right, hn, zero_sub, neg_sq,
      poleCoordinate_sq]
    have h : (2 : ℝ)^2 ≤ a^2 := pow_le_pow_left₀ (by norm_num) ha 2
    linarith [sq_nonneg a]
  have hdist {i j : Fin n ⊕ Fin 2} (hij : i ≠ j) : 2 ≤ dist (f i) (f j) := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hne : i ≠ j := fun h => hij (congrArg Sum.inl h)
        apply two_le_dist_of_sq
        change 4 ≤ dist (appendCoordinate (code i) 0) (appendCoordinate (code j) 0)^2
        rw [appendCoordinate_dist_sq]
        simpa using four_le_dist_sq (hcode.2 hne)
      | inr j => exact hmixed i j
    | inr i =>
      cases j with
      | inl j =>
        rw [dist_comm]
        exact hmixed j i
      | inr j =>
        have hne : i ≠ j := fun h => hij (congrArg Sum.inr h)
        exact lastAxisPair_separation d ha₁ hne
  let e : Fin (n+2) ≃ Fin n ⊕ Fin 2 := finSumFinEquiv.symm
  exact ⟨f ∘ e, fun i => hmem (e i), by intro i j hij; exact hdist (e.injective.ne hij)⟩

theorem sphericalCodeNumber_add_two_le_succ (d : ℕ) {a : ℝ} (ha : 2 ≤ a) :
    sphericalCodeNumber d a + 2 ≤ sphericalCodeNumber (d+1) a := by
  obtain ⟨code, hcode⟩ := (sphericalCodeNumber_spec d a).1
  obtain ⟨g, hg⟩ := extend_code_add_two ha hcode
  exact (sphericalCodeNumber_spec (d+1) a).2 hg

/-- A planar regular hexagon fits on every sphere of radius at least two. -/
theorem six_le_sphericalCodeNumber_two {a : ℝ} (ha : 2 ≤ a) : 6 ≤ sphericalCodeNumber 2 a := by
  have ha₁ : 1 < a := (by norm_num : (1 : ℝ) < 2).trans_le ha
  have ha₀ : 0 < a := zero_lt_one.trans ha₁
  rw [Planar.planar_sphericalCodeNumber ha₁]
  apply Nat.le_floor
  have hθ : 0 < Real.arcsin (1/a) := Real.arcsin_pos.mpr (by positivity)
  have hr : 1/a ≤ 1/2 := (div_le_div_iff₀ ha₀ (by norm_num : (0:ℝ) < 2)).mpr (by linarith)
  have hsin : Real.arcsin (1/2) = Real.pi/6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hθ' := Real.arcsin_le_arcsin hr
  rw [hsin] at hθ'
  apply (le_div_iff₀ hθ).mpr
  change (6 : ℝ) * Real.arcsin (1/a) ≤ Real.pi
  linarith only [hθ']

/-- Start with six planar points and append two poles per additional dimension. -/
theorem two_mul_add_two_le_sphericalCodeNumber {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 2 ≤ a) :
    2*d + 2 ≤ sphericalCodeNumber d a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => exact six_le_sphericalCodeNumber_two ha
  | succ k ih =>
    change 2*((2+k)+1) + 2 ≤ sphericalCodeNumber ((2+k)+1) a
    calc
      _ = (2*(2+k) + 2) + 2 := by omega
      _ ≤ sphericalCodeNumber (2+k) a + 2 := Nat.add_le_add_right ih 2
      _ ≤ _ := sphericalCodeNumber_add_two_le_succ (2+k) ha

end

#print axioms sphericalCodeNumber_one
#print axioms extend_code_add_two
#print axioms two_mul_add_two_le_sphericalCodeNumber

end Journal.AxisCode
