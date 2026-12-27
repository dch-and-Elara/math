import Network.FanoLinear
import Network.DecoderOnly
import Network.FormatSections
import Mathlib.Topology.MetricSpace.Pseudo.Basic

namespace Network

open Set Filter
open scoped _root_.Topology NNReal

section Cone

variable {X : Type*} [PseudoMetricSpace X]

/-- Finite McShane approximation on a compact box. The formula exposes the
    centers and uses the original Lipschitz constant. -/
theorem format_finite_cones {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {f : X → ℝ} {L : NNReal} (hf : LipschitzWith L f) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset X, ∃ hA : A.Nonempty,
      let g (x : X) := A.inf' hA (fun a => f a + (L : ℝ) * dist x a)
      LipschitzWith L g ∧ ∀ x ∈ K, f x ≤ g x ∧ g x ≤ f x + ε := by
  classical
  let δ := ε / (2 * ((L : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B, _, hB, hcov⟩ := hK.finite_cover_balls hδ
  let A := hB.toFinset
  have hcover : K ⊆ ⋃ x ∈ A, Metric.ball x δ := by simpa [A] using hcov
  obtain ⟨x₀, hx₀⟩ := hne
  have hA : A.Nonempty := by
    obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp (hcover hx₀)
    exact ⟨a, ha⟩
  let g (x : X) := A.inf' hA (fun a => f a + (L : ℝ) * dist x a)
  refine ⟨A, hA, ?_, ?_⟩
  · change LipschitzWith L g
    have hbound (x y : X) : g x ≤ g y + (L : ℝ) * dist x y := by
      obtain ⟨a, ha, hae⟩ := Finset.exists_mem_eq_inf' hA (fun a => f a + (L : ℝ) * dist y a)
      have h₁ : g x ≤ f a + (L : ℝ) * dist x a := Finset.inf'_le _ ha
      have h₂ := mul_le_mul_of_nonneg_left (dist_triangle x y a) L.coe_nonneg
      dsimp only [g]
      rw [hae]
      linarith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, abs_le]
    have hx := hbound x y
    have hy := hbound y x
    rw [dist_comm y x] at hy
    constructor <;> linarith
  · intro x hx
    change f x ≤ g x ∧ g x ≤ f x + ε
    constructor
    · apply Finset.le_inf'
      intro a _
      have hd := (hf.dist_le_mul x a)
      rw [Real.dist_eq] at hd
      linarith [(le_abs_self (f x - f a)).trans hd]
    · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hcover hx)
      have hxa' : dist x a < δ := hxa
      have h₁ : g x ≤ f a + (L : ℝ) * dist x a := Finset.inf'_le _ ha
      have hd := hf.dist_le_mul a x
      rw [Real.dist_eq, dist_comm a x] at hd
      have h₂ : f a - f x ≤ (L : ℝ) * dist x a := (le_abs_self _).trans hd
      have h₃ : 2 * (L : ℝ) * dist x a ≤ 2 * (L : ℝ) * δ :=
        mul_le_mul_of_nonneg_left hxa'.le (by positivity)
      have h₄ : 2 * ((L : ℝ) + 1) * δ = ε := by
        dsimp [δ]
        field_simp
      linarith [le_of_lt hδ]

end Cone

section Saturation

variable {s d b : ℕ} {S : SideInfo s}

private def formatSideMap (i : Fin s) :
    Source (fun _ : Fin s => d) →L[ℝ] ((j : S i) → Block d) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.val

private def formatDemandMap (i : Fin s) :
    Source (fun _ : Fin s => d) →L[ℝ] Block d := ContinuousLinearMap.proj i

/-- Secants of a set on which there is simultaneous exact reconstruction.
    The normalized differences converge to the raw direction and its
    candidate encoder derivative. -/
def FormatExactSecants (f : IndexCode S d b ℝ ℝ)
    (x : Source (fun _ : Fin s => d))
    (J : Source (fun _ : Fin s => d) →L[ℝ] Block b) : Prop :=
  ∀ h : Source (fun _ : Fin s => d), ∃ (w : ℕ → Source (fun _ : Fin s => d)) (a : ℕ → ℝ),
    (∀ k i, f.decode i (f.send (w k), fun j => w k j) = w k i) ∧
    Tendsto (fun k => a k • (w k - x)) atTop (𝓝 h) ∧
    Tendsto (fun k => a k • (f.send (w k) - f.send x)) atTop (𝓝 (J h))

/-- The linear-code conclusion of the density-secant argument of §6.1.
    Only Lipschitz bounds between reached tuples are needed here. -/
theorem format_saturation_secants (f : IndexCode S d b ℝ ℝ)
    (x : Source (fun _ : Fin s => d))
    (J : Source (fun _ : Fin s => d) →L[ℝ] Block b)
    (hExact : ∀ i, f.decode i (f.send x, fun j => x j) = x i)
    (hsec : FormatExactSecants f x J)
    {L : NNReal} (hL : DecoderGains f L) :
    ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g := by
  have hker (i : Fin s) (h : Source (fun _ : Fin s => d))
      (hh : J.prod (formatSideMap (S := S) (d := d) i) h = 0) : formatDemandMap (d := d) i h = 0 := by
    obtain ⟨w, a, hw, ht, hs⟩ := hsec h
    have h₁ : J h = 0 := congrArg Prod.fst hh
    have h₂ : formatSideMap (S := S) (d := d) i h = 0 := congrArg Prod.snd hh
    have hd : Tendsto (fun k => a k • (w k i - x i)) atTop (𝓝 (formatDemandMap (d := d) i h)) := by
      have hD := ((formatDemandMap (d := d) i).continuous.tendsto h).comp ht
      change Tendsto (fun k => a k • (w k i - x i)) atTop (𝓝 (formatDemandMap (d := d) i h)) at hD
      exact hD
    have ht₂ : Tendsto (fun k => a k • ((fun j : S i => w k j) - (fun j : S i => x j)))
        atTop (𝓝 (0 : (j : S i) → Block d)) := by
      have hSide := ((formatSideMap (S := S) (d := d) i).continuous.tendsto h).comp ht
      change Tendsto (fun k => a k • ((fun j : S i => w k j) - (fun j : S i => x j)))
        atTop (𝓝 (formatSideMap (S := S) (d := d) i h)) at hSide
      rwa [h₂] at hSide
    have hp : Tendsto (fun k => a k • ((f.send (w k), fun j : S i => w k j) -
        (f.send x, fun j : S i => x j))) atTop (𝓝 (0 : Block b × ((j : S i) → Block d))) := by
      rw [h₁] at hs
      exact hs.prodMk_nhds ht₂
    have hle := le_of_tendsto_of_tendsto' hd.norm (hp.norm.const_mul (L : ℝ)) (fun k => by
      have h := (hL i).dist_le_mul (f.send (w k), fun j => w k j) (f.send x, fun j => x j)
      rw [hw k i, hExact i] at h
      simp only [dist_eq_norm] at h
      simp only [norm_smul, Real.norm_eq_abs]
      rw [mul_left_comm (L : ℝ)]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
    simpa only [norm_zero, mul_zero, norm_le_zero_iff] using hle
  choose T hT using fun i => format_factor_kernel (J.prod (formatSideMap (S := S) (d := d) i))
    (formatDemandMap (d := d) i) (hker i)
  refine ⟨⟨J.toLinearMap, fun i => (T i).toLinearMap⟩, fun y i => ?_⟩
  exact hT i y

end Saturation

#print axioms Network.format_finite_cones
#print axioms Network.format_saturation_secants

end Network
