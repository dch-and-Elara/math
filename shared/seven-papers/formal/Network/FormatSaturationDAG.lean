import Network.FormatSaturation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal

variable {s d b : ℕ} {S : SideInfo s}

private abbrev Complement (A : Finset (Fin s)) (d : ℕ) :=
  (i : {i : Fin s // i ∉ A}) → Block d

/-- Decode by increasing dependency depth. Outside the chosen acyclic
    set only the original complement coordinates are returned. Inside,
    a step supplies each receiver precisely its declared side groups. -/
noncomputable def formatAcyclicInverse (f : IndexCode S d b ℝ ℝ) (A : Finset (Fin s)) :
    ℕ → Block b × Complement A d → (Fin s → Block d)
  | 0, yz => fun i => if hi : i ∉ A then yz.2 ⟨i,hi⟩ else 0
  | k+1, yz => fun i => if hi : i ∉ A then yz.2 ⟨i,hi⟩
      else f.decode i (yz.1,fun j => formatAcyclicInverse f A k yz j)

theorem format_acyclic_inverse_exact (f : IndexCode S d b ℝ ℝ) (A : Finset (Fin s))
    (rank : Fin s → ℕ) (hrank : ∀ i ∈ A, ∀ j : S i, j.val ∈ A → rank j < rank i)
    (x : Fin s → Block d) (hex : ∀ i, f.decode i (f.send x,fun j => x j) = x i) :
    ∀ k i, (i ∉ A ∨ rank i < k) →
      formatAcyclicInverse f A k (f.send x,fun j => x j) i = x i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp [formatAcyclicInverse, hi.resolve_right (Nat.not_lt_zero _)]
  | succ k ih =>
    intro i hi
    by_cases hn : i ∉ A
    · simp [formatAcyclicInverse, hn]
    have hi' := hi.resolve_left hn
    have hport : (fun j : S i => formatAcyclicInverse f A k (f.send x,fun j => x j) j) =
        fun j : S i => x j := by
      funext j
      by_cases hj : j.val ∈ A
      · exact ih j (Or.inr ((hrank i (not_not.mp hn) j hj).trans_le (Nat.le_of_lt_succ hi')))
      · exact ih j (Or.inl hj)
    simpa only [formatAcyclicInverse, dite_eq_right hn, hport] using hex i

theorem format_acyclic_inverse_gain (f : IndexCode S d b ℝ ℝ) (A : Finset (Fin s))
    {L : NNReal} (hL : DecoderGains f L) (k : ℕ) :
    LipschitzWith ((max 1 L)^k) (formatAcyclicInverse f A k) := by
  induction k with
  | zero =>
    apply LipschitzWith.of_dist_le_mul
    intro yz wz
    simp only [pow_zero, NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    by_cases hi : i ∉ A
    · simp only [formatAcyclicInverse, dite_eq_left hi]
      exact (dist_le_pi_dist yz.2 wz.2 ⟨i,hi⟩).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
    · simp [formatAcyclicInverse, hi]
  | succ k ih =>
    let C := max 1 L
    have hC : 1 ≤ (C:ℝ) := by exact_mod_cast (le_max_left 1 L)
    apply LipschitzWith.of_dist_le_mul
    intro yz wz
    have h₁ : dist yz wz ≤ (C:ℝ)^k * dist yz wz :=
      le_mul_of_one_le_left dist_nonneg (one_le_pow₀ hC)
    have h₂ : dist yz wz ≤ (C:ℝ)^(k+1) * dist yz wz :=
      le_mul_of_one_le_left dist_nonneg (one_le_pow₀ hC)
    change dist (formatAcyclicInverse f A (k+1) yz) (formatAcyclicInverse f A (k+1) wz) ≤ _
    rw [show ((max 1 L)^(k+1):NNReal) = C^(k+1) from rfl, NNReal.coe_pow]
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    by_cases hi : i ∉ A
    · simp only [formatAcyclicInverse, dite_eq_left hi]
      exact ((dist_le_pi_dist yz.2 wz.2 ⟨i,hi⟩).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)).trans h₂
    · simp only [formatAcyclicInverse, dite_eq_right hi]
      have hport : dist (yz.1, fun j : S i => formatAcyclicInverse f A k yz j)
          (wz.1, fun j : S i => formatAcyclicInverse f A k wz j) ≤ (C:ℝ)^k * dist yz wz := by
        rw [Prod.dist_eq, max_le_iff]
        refine ⟨((by rw [Prod.dist_eq]; exact le_max_left _ _ : dist yz.1 wz.1 ≤ dist yz wz)).trans h₁, ?_⟩
        apply (dist_pi_le_iff (by positivity)).mpr
        intro j
        exact (dist_le_pi_dist (formatAcyclicInverse f A k yz) (formatAcyclicInverse f A k wz) j).trans
          (by simpa [C] using ih.dist_le_mul yz wz)
      calc
        _ ≤ (L:ℝ)*((C:ℝ)^k * dist yz wz) := (hL i).dist_le_mul _ _ |>.trans
          (mul_le_mul_of_nonneg_left hport L.coe_nonneg)
        _ ≤ (C:ℝ)*((C:ℝ)^k * dist yz wz) := mul_le_mul_of_nonneg_right
          (show (L:ℝ) ≤ C by exact_mod_cast le_max_right 1 L) (by positivity)
        _ = _ := by rw [pow_succ]; ring

/-- The finite actual composition gives a common global inverse map on
    successful inputs, with no sender continuity in this step. -/
theorem format_acyclic_inverse (f : IndexCode S d b ℝ ℝ) (A : Finset (Fin s))
    (rank : Fin s → ℕ) (hrank : ∀ i ∈ A, ∀ j : S i, j.val ∈ A → rank j < rank i)
    {L : NNReal} (hL : DecoderGains f L) :
    ∃ (H : Block b × Complement A d → (Fin s → Block d)) (C : NNReal),
      LipschitzWith C H ∧ ∀ x, (∀ i, f.decode i (f.send x,fun j => x j) = x i) →
      H (f.send x, fun j => x j) = x := by
  let k := (Finset.univ.sup rank)+1
  refine ⟨formatAcyclicInverse f A k, _, format_acyclic_inverse_gain f A hL k, ?_⟩
  intro x hx
  funext i
  exact format_acyclic_inverse_exact f A rank hrank x hx k i
    (Or.inr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))))

#print axioms Network.format_acyclic_inverse

private abbrev Raw (s d : ℕ) := Fin s → Block d
private abbrev Reached (A : Finset (Fin s)) (d b : ℕ) := Block b × Complement A d

def FormatAllSecants {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Set V) (x : V) : Prop :=
  ∀ v : V, ∃ (w : ℕ → V) (a : ℕ → ℝ), (∀ n, w n ∈ K) ∧
    Tendsto w atTop (𝓝[K] x) ∧ Tendsto (fun n => a n • (w n - x)) atTop (𝓝 v)

/-- Classical facts about finite-dimensional Lebesgue measure. The inputs
    refer only to sets and maps of finite-dimensional normed spaces. -/
structure FormatSaturationMeasure (A : Finset (Fin s)) (d b : ℕ) where
  lusin : ∀ (E : Set (Raw s d)) (F : Raw s d → Block b), MeasurableSet E →
    volume E ≠ 0 → Measurable F → ∃ K ⊆ E, IsCompact K ∧ volume K ≠ 0 ∧ ContinuousOn F K
  density : ∀ K : Set (Raw s d), IsCompact K → volume {x | x ∈ K ∧ ¬ FormatAllSecants K x} = 0
  criticalImage : Module.finrank ℝ (Reached A d b) = Module.finrank ℝ (Raw s d) →
    ∀ (H : Reached A d b → Raw s d) (C : NNReal), LipschitzWith C H →
    volume (H '' {z | ¬ ∃ D : Reached A d b ≃L[ℝ] Raw s d,
      HasFDerivAt H (D : Reached A d b →L[ℝ] Raw s d) z}) = 0
  lowerImage : Module.finrank ℝ (Reached A d b) < Module.finrank ℝ (Raw s d) →
    ∀ (H : Reached A d b → Raw s d) (C : NNReal), LipschitzWith C H → volume (range H) = 0

private theorem format_acyclic_dimensions (A : Finset (Fin s)) :
    Module.finrank ℝ (Reached A d b) + A.card*d = Module.finrank ℝ (Raw s d) + b := by
  classical
  have h : Fintype.card {i : Fin s // i ∉ A} + A.card = s := by
    rw [Fintype.card_subtype_compl (· ∈ A), Fintype.card_coe, Fintype.card_fin]
    exact Nat.sub_add_cancel (by simpa using A.card_le_univ)
  change Module.finrank ℝ (Block b × Complement A d) + A.card*d =
    Module.finrank ℝ (Fin s → Block d) + b
  simp only [Complement, Block, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, mul_one, Nat.cast_id]
  rw [add_assoc, ← add_mul, h, add_comm]

/-- Positive-measure exactness gives the acyclic width bound. At equality
    it also gives a same-width ordinary real-linear code. -/
theorem format_acyclic_saturation_measure (f : IndexCode S d b ℝ ℝ) (A : Finset (Fin s))
    (rank : Fin s → ℕ) (hrank : ∀ i ∈ A, ∀ j : S i, j.val ∈ A → rank j < rank i)
    {L : NNReal} (hL : DecoderGains f L) (hm : Measurable f.send)
    (G : FormatSaturationMeasure A d b) (E : Set (Raw s d)) (hE : MeasurableSet E)
    (hvol : volume E ≠ 0) (hex : ∀ x ∈ E, ∀ i,
      f.decode i (f.send x,fun j => x j) = x i) :
    A.card*d ≤ b ∧ (b = A.card*d → ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g) := by
  obtain ⟨H,C,hHC,hH⟩ := format_acyclic_inverse f A rank hrank hL
  have hdim := format_acyclic_dimensions (d := d) (b := b) A
  constructor
  · by_contra! hn
    apply hvol
    apply measure_mono_null (t := range H)
    · intro x hx
      exact ⟨(f.send x,fun j => x j),hH x (hex x hx)⟩
    · exact G.lowerImage (by omega) H C hHC
  · intro he
    obtain ⟨K,hKE,hK,hvolK,hcont⟩ := G.lusin E f.send hE hvol hm
    let Bad : Set (Raw s d) := H '' {z | ¬ ∃ D : Reached A d b ≃L[ℝ] Raw s d,
      HasFDerivAt H (D : Reached A d b →L[ℝ] Raw s d) z}
    have hB : volume Bad = 0 := G.criticalImage (by omega) H C hHC
    have hD := G.density K hK
    obtain ⟨x,hx,hgood,hinv⟩ : ∃ x ∈ K, FormatAllSecants K x ∧ x ∉ Bad := by
      classical
      by_contra! h
      apply hvolK
      apply measure_mono_null (t := {x | x ∈ K ∧ ¬ FormatAllSecants K x} ∪ Bad) _
        (measure_union_null hD hB)
      intro x hx
      by_cases hs : FormatAllSecants K x
      · exact Or.inr (h x hx hs)
      · exact Or.inl ⟨hx,hs⟩
    have hh := hH x (hex x (hKE hx))
    have hreg : ∃ D : Reached A d b ≃L[ℝ] Raw s d,
        HasFDerivAt H (D : Reached A d b →L[ℝ] Raw s d) (f.send x,fun j => x j) := by
      by_contra h
      exact hinv ⟨_,h,hh⟩
    obtain ⟨D,hder⟩ := hreg
    have hp : Continuous (fun y : Raw s d => fun j : {j : Fin s // j ∉ A} => y j) :=
      continuous_pi fun j => continuous_apply j.val
    exact format_saturation_inverse_point (Z := Complement A d) f (fun y j => y j.val) H
      ((hcont x hx).prodMk hp.continuousWithinAt) hx (fun y hy => hH y (hex y (hKE hy)))
      hder (fun y hy => hex y (hKE hy)) hgood hL

#print axioms Network.format_acyclic_saturation_measure

end Network
