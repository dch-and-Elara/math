import Width.WordRatio
import Width.Orbit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set
open scoped Matrix BigOperators Topology

namespace Width

/-- A continuous monotone homogeneous gauge restricted to the nonnegative cone. -/
structure ConeGauge (I : Type*) where
  V : (I → ℝ) → ℝ
  pos : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < V x
  mono : ∀ x y : I → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ y i) → V x ≤ V y
  hom : ∀ (c : ℝ) (x : I → ℝ), 0 ≤ c → (∀ i, 0 ≤ x i) → V (c • x) = c * V x
  continuous : Continuous V

def ConeGauge.unit {I : Type*} (G : ConeGauge I) : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ G.V x = 1}

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem ConeGauge.unit_bounds (G : ConeGauge I) :
    ∃ M a : ℝ, 0 < a ∧ ∀ x ∈ G.unit, (∀ i, 0 ≤ x i ∧ x i ≤ M) ∧ a ≤ ∑ i, x i := by
  classical
  let e : I → I → ℝ := fun i j => if j = i then 1 else 0
  have hnon (i : I) : ∀ j, 0 ≤ e i j := by intro j; by_cases h : j = i <;> simp [e,h]
  have hne (i : I) : e i ≠ 0 := by
    intro he
    have h := congrFun he i
    simp [e] at h
  let b : I → ℝ := fun i => (G.V (e i))⁻¹
  have hb i : 0 < b i := inv_pos.mpr (G.pos _ (hnon i) (hne i))
  let m := max 1 (G.V 1)
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨∑ i, b i, m⁻¹, inv_pos.mpr hm, ?_⟩
  intro x hx
  refine ⟨fun i => ⟨hx.1 i, ?_⟩, ?_⟩
  · have hmono := G.mono (x i • e i) x
        (fun j => mul_nonneg (hx.1 i) (hnon i j)) (fun j => by
          by_cases h : j = i
          · subst j; simp [e]
          · simpa [e,h,Pi.smul_apply,smul_eq_mul] using hx.1 j)
    rw [G.hom _ _ (hx.1 i) (hnon i), hx.2] at hmono
    have hi : x i ≤ b i := by simpa only [b,one_div] using (le_div_iff₀ (G.pos _ (hnon i) (hne i))).mpr hmono
    exact hi.trans (Finset.single_le_sum (fun j _ => (hb j).le) (Finset.mem_univ i))
  · let k := ∑ i, x i
    have hk : 0 ≤ k := Finset.sum_nonneg (fun i _ => hx.1 i)
    have hh := G.mono x (k • (1 : I → ℝ)) hx.1 (fun i => by
      change x i ≤ k * 1
      rw [mul_one]
      exact Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i))
    rw [hx.2,G.hom _ _ hk (by simp)] at hh
    have h' := hh.trans (mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (G.V 1)) hk)
    change m⁻¹ ≤ k
    rw [← one_div]
    exact (div_le_iff₀ hm).mpr (by simpa [mul_comm] using h')

theorem ConeGauge.compact_unit (G : ConeGauge I) : IsCompact G.unit := by
  obtain ⟨M,a,ha,hm⟩ := G.unit_bounds
  have heq : G.unit = Set.Icc (fun _ => 0) (fun _ => M) ∩ {x | G.V x = 1} := by
    ext x
    constructor
    · intro h
      exact ⟨⟨h.1, fun i => ((hm x h).1 i).2⟩,h.2⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_eq G.continuous continuous_const)

def coneBox {I : Type*} (p : I → ℝ) (e : ℝ) : Set (I → ℝ) :=
  {x | InRatioInterval x p (1-e) (1+e)}

omit [Fintype I] [DecidableEq I] in theorem ratio_of_nested_boxes {x y p : I → ℝ} {e : ℝ}
    (he : 0 ≤ e) (he₁ : e ≤ 1/8) (hp : ∀ i, 0 ≤ p i)
    (hx : x ∈ coneBox p e) (hy : y ∈ coneBox p (e/8)) :
    InRatioInterval x y (1-2*e) (1+2*e) := by
  intro i
  have he₂ : 0 ≤ 1-2*e := by linarith
  have hq : e*e ≤ e/8 := by nlinarith [mul_le_mul_of_nonneg_left he₁ he]
  constructor
  · calc
      _ ≤ (1-2*e)*((1+e/8)*p i) := mul_le_mul_of_nonneg_left (hy i).2 he₂
      _ ≤ (1-e)*p i := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hp i)
        nlinarith
      _ ≤ _ := (hx i).1
  · calc
      _ ≤ (1+e)*p i := (hx i).2
      _ ≤ (1+2*e)*((1-e/8)*p i) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hp i)
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (hy i).1 (by linarith)

omit [Fintype I] [DecidableEq I] in theorem outer_box_of_ratio {x y p : I → ℝ} {e l u : ℝ}
    (he : 0 ≤ e) (he₁ : e ≤ 1/8) (hp : ∀ i, 0 ≤ p i)
    (hy : y ∈ coneBox p (e/8)) (h : InRatioInterval x y l u)
    (hl : 1-2*e ≤ l) (hu : u ≤ 1+2*e) (hyn : ∀ i, 0 ≤ y i) :
    x ∈ coneBox p (3*e) := by
  intro i
  have hq : e*e ≤ e/8 := by nlinarith [mul_le_mul_of_nonneg_left he₁ he]
  constructor
  · calc
      _ ≤ (1-2*e)*((1-e/8)*p i) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hp i)
        nlinarith
      _ ≤ (1-2*e)*y i := mul_le_mul_of_nonneg_left (hy i).1 (by linarith)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hl (hyn i)).trans (h i).1
  · calc
      _ ≤ (1+2*e)*y i := (h i).2.trans (mul_le_mul_of_nonneg_right hu (hyn i))
      _ ≤ (1+2*e)*((1+e/8)*p i) := mul_le_mul_of_nonneg_left (hy i).2 (by linarith)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hp i)
        nlinarith

omit [DecidableEq I] in theorem unit_ratio_anchors (G : ConeGauge I) {x y : I → ℝ} {l u : ℝ}
    (hx : x ∈ G.unit) (hy : y ∈ G.unit) (hl : 0 ≤ l) (h : InRatioInterval x y l u) :
    l ≤ 1 ∧ 1 ≤ u := by
  have h₁ := G.mono (l • y) x (fun i => mul_nonneg hl (hy.1 i)) (fun i => (h i).1)
  rw [G.hom _ _ hl hy.1, hx.2, hy.2, mul_one] at h₁
  have hyne : y ≠ 0 := by
    intro he
    have hz := G.hom 0 y (by simp) hy.1
    have hzero : G.V 0 = 0 := by simpa using hz
    exact one_ne_zero (hy.2.symm.trans (he ▸ hzero))
  have hi : ∃ i, 0 < y i := by
    by_contra! hbad
    exact hyne (funext fun i => le_antisymm (hbad i) (hy.1 i))
  obtain ⟨i,hi⟩ := hi
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_left ((hx.1 i).trans (h i).2) hi
  have h₂ := G.mono x (u • y) hx.1 (fun i => (h i).2)
  rw [G.hom _ _ hu hy.1, hx.2, hy.2, mul_one] at h₂
  exact ⟨h₁,h₂⟩

omit [Fintype I] [DecidableEq I] in theorem inner_box_of_short_ratio {x y p : I → ℝ} {e l u : ℝ}
    (he : 0 ≤ e) (he₁ : e ≤ 1/8) (hp : ∀ i, 0 ≤ p i)
    (hy : y ∈ coneBox p (e/8)) (hyn : ∀ i, 0 ≤ y i) (h : InRatioInterval x y l u)
    (hl : l ≤ 1) (hu : 1 ≤ u) (hw : u-l ≤ e/4) :
    x ∈ coneBox p e := by
  intro i
  have he₂ : e*e ≤ e/8 := by nlinarith [mul_le_mul_of_nonneg_left he₁ he]
  have hl' : 1-e/4 ≤ l := by linarith
  have hu' : u ≤ 1+e/4 := by linarith
  constructor
  · calc
      _ ≤ (1-e/4)*((1-e/8)*p i) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hp i)
        nlinarith
      _ ≤ (1-e/4)*y i := mul_le_mul_of_nonneg_left (hy i).1 (by linarith)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hl' (hyn i)).trans (h i).1
  · calc
      _ ≤ (1+e/4)*y i := (h i).2.trans (mul_le_mul_of_nonneg_right hu' (hyn i))
      _ ≤ (1+e/4)*((1+e/8)*p i) := mul_le_mul_of_nonneg_left (hy i).2 (by linarith)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hp i)
        nlinarith

/-- The broad box permits use of the algebraic sign patch. Unit normalization
    then anchors the narrow ratio interval and gives an invariant inner box. -/
theorem local_return_selfmap (G : ConeGauge I) (Z : Set (I → ℝ))
    (P : Matrix I I ℝ) (p y : I → ℝ) (e : ℝ) (he : 0 < e) (he₁ : e ≤ 1/8)
    (hp : p ∈ G.unit) (hy : y ∈ G.unit) (hclose : y ∈ coneBox p (e/8))
    (hZ : Set.MapsTo (fun x => P *ᵥ x) Z Z)
    (hpatch : Z ∩ coneBox p (3*e) ⊆ G.unit)
    (hratio : ∀ x ∈ Z ∩ G.unit ∩ coneBox p e, ∃ l u, (1-2*e ≤ l) ∧ (u ≤ 1+2*e) ∧
      u-l ≤ e/4 ∧ InRatioInterval (P *ᵥ x) y l u) :
    Set.MapsTo (fun x => P *ᵥ x) (Z ∩ G.unit ∩ coneBox p e) (Z ∩ G.unit ∩ coneBox p e) := by
  intro x hx
  obtain ⟨l,u,hl,hu,hw,h⟩ := hratio x hx
  have hz : P *ᵥ x ∈ Z := hZ hx.1.1
  have hunit : P *ᵥ x ∈ G.unit :=
    hpatch ⟨hz,outer_box_of_ratio he.le he₁ hp.1 hclose h hl hu hy.1⟩
  have ha := unit_ratio_anchors G hunit hy (by linarith) h
  exact ⟨⟨hz,hunit⟩,inner_box_of_short_ratio he.le he₁ hp.1 hclose hy.1 h ha.1 ha.2 hw⟩

/-- From an invariant nonempty part of the positive unit sphere to a
    genuine eigenvector of the same normalized return matrix. -/
theorem fixed_vector_of_unit_selfmap (G : ConeGauge I) (P : Matrix I I ℝ)
    (K : Set (I → ℝ)) (hK : K.Nonempty) (hKU : K ⊆ G.unit)
    (hP : Set.MapsTo (fun x => P *ᵥ x) K K) :
    ∃ y : I → ℝ, y ≠ 0 ∧ P *ᵥ y = y := by
  obtain ⟨p,hp⟩ := hK
  obtain ⟨M,a,ha,hm⟩ := G.unit_bounds
  let x : ℕ → I → ℝ := fun n => (fun v => P *ᵥ v)^[n] p
  have h (n : ℕ) : x n ∈ K := hP.iterate n hp
  exact fixed_vector_of_bounded_orbit P x M a ha
    (fun n => (Function.iterate_succ_apply' _ _ _).symm)
    (fun n i => (hm _ (hKU (h n))).1 i)
    (fun n => (hm _ (hKU (h n))).2)

end Width



