import Network.SourceVectorRates
import Network.SourceVectorDimension

namespace Network.VectorSource
open Set Filter
open scoped _root_.Topology
variable {m s n : ℕ} (G : Topology s n) {K : Set (Block m)}

/-- Full ambient dimension, at each fixed block size, with each gate's
    own gain bound preserved in the flattened sup norm. -/
theorem full_finite (hm : 0 < m) (hd : assouadDim K = m)
    {d : Fin s → ℕ} {b : Fin n → ℕ} (L : Fin n → NNReal) :
    (∃ f : Analog G (wide m d) b, Exact G K f ∧ Gains G L f) ↔
    (∃ g : Linear G (wide m d) b, Network.Exact G univ (fun v => g v) ∧
      ∀ v, ‖g v‖ ≤ (L v : ℝ)) := by
  constructor
  · rintro ⟨f,he,hl⟩
    exact patch_linearize G (full_patches hm hd) f he hl
  · rintro ⟨g,he,hl⟩
    exact ⟨fun v => g v,fun x _ => he x (fun _ _ => trivial),
      fun v => LipschitzWith.of_dist_le_mul (fun x y =>
        ((g v).lipschitzWith.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (hl v) dist_nonneg))⟩

theorem linear_vector_rate (hm : 0 < m) {z : Rate G} (hz : z ∈ LinearRates G) :
    scaleSource G (m:ℝ)⁻¹ z ∈ ExactLimits G K := by
  obtain ⟨d,b,N,hN,g,hg,rfl⟩ := hz
  let k (j : ℕ) := j+1
  let t (j : ℕ) := k j * m
  have ht (j : ℕ) : (0:ℝ) < t j := by unfold t k; positivity
  let X := fun j i => k j * d i
  let Y := fun j i => t j * b i
  let L := fun v => ‖g v‖₊
  let f : Analog G d b := fun v => g v
  have hF (j : ℕ) : ∃ F : Analog G (wide m (X j)) (Y j), Network.Exact G univ F ∧
      Gains G L F := by
    have heq : wide m (X j) = fun i => t j * d i := by
      funext i; simp only [wide,X,t]; ring
    rw [heq]
    exact ⟨parallel G f (t j),parallel_exact G f hg _,
      parallel_gains G f (fun v => (g v).lipschitzWith) _⟩
  refine ⟨X,Y,fun j => t j * N,L,fun j => mul_pos (ht j) hN,?_,?_,?_⟩
  · have hk : Tendsto (fun j => (k j:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [t,Nat.cast_mul] using
      (hk.atTop_mul_const (Nat.cast_pos.mpr hm)).atTop_mul_const hN
  · intro j
    obtain ⟨F,he,hl⟩ := hF j
    exact ⟨F,fun x _ => he x (fun _ _ => trivial),hl⟩
  · have he (j) : normalized G (X j) (Y j) (t j * N) =
        scaleSource G (m:ℝ)⁻¹ (normalized G d b N) := by
      apply Prod.ext
      · funext i
        have hk : (0:ℝ) < k j := by unfold k; positivity
        simp only [normalized,scaleSource,X,t,Nat.cast_mul]
        field_simp
      · funext i
        simp only [normalized,scaleSource,Y,Nat.cast_mul]
        exact mul_div_mul_left _ _ (ht j).ne'
    simp only [he,tendsto_const_nhds]

/-- The original real linear region counts scalar source coordinates.
    The factor m changes only the source unit, never a wire width. -/
theorem full_region (hm : 0 < m) (hd : assouadDim K = m) :
    ExactRegion G K = scaleSource G m ⁻¹' LinearRegion G := by
  apply le_antisymm
  · have hc : IsClosed (LinearRegion G) := isClosed_closure
    apply closure_minimal _ (hc.preimage (continuous_scaleSource G m))
    rintro z ⟨d,b,N,L,hN,_,hf,hz⟩
    apply mem_closure_of_tendsto ((continuous_scaleSource G m).continuousAt.tendsto.comp hz)
    apply Eventually.of_forall
    intro j
    obtain ⟨g,hg,_⟩ := (full_finite G hm hd L).mp (hf j)
    refine ⟨wide m (d j),b j,N j,hN j,g,hg,?_⟩
    refine Prod.ext ?_ rfl
    dsimp only [Function.comp_apply]
    funext i
    simp only [scaleSource,normalized,wide,Nat.cast_mul]
    ring
  · intro z hz
    have ht : MapsTo (scaleSource G (m:ℝ)⁻¹) (LinearRates G) (ExactLimits G K) :=
      fun _ h => linear_vector_rate G hm h
    have he := (ht.closure (continuous_scaleSource G (m:ℝ)⁻¹)) hz
    rwa [scaleSource_mul,inv_mul_cancel₀ (Nat.cast_pos.mpr hm).ne',scaleSource_one] at he

#print axioms Network.VectorSource.full_finite
#print axioms Network.VectorSource.full_region
end Network.VectorSource
