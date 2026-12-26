import Gaussian.CodeCardinality
import Mathlib.Data.Fintype.Quotient
import Mathlib.Analysis.Normed.Module.Basic

namespace Journal.Gaussian

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

private theorem radial_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {a δ : ℝ} (ha : δ < a) (h : |‖x‖ - a| ≤ δ) :
    ∃ y ∈ Metric.sphere (0 : E) a, dist x y ≤ δ := by
  have hx : 0 < ‖x‖ := by linarith [(abs_le.mp h).1]
  have ha₀ := (abs_nonneg _).trans h
  have ha' : 0 < a := ha₀.trans_lt ha
  refine ⟨(a / ‖x‖) • x, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos ha' hx), div_mul_cancel₀ _ hx.ne']
  · have hh : x - (a / ‖x‖) • x = (1 - a / ‖x‖) • x := by rw [sub_smul,one_smul]
    rw [dist_eq_norm, hh,norm_smul, Real.norm_eq_abs]
    calc
      _ = |(1 - a / ‖x‖) * ‖x‖| := by rw [abs_mul,abs_of_pos hx]
      _ ≤ _ := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hx.ne']; exact h

theorem annular_code_bound (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ i, |‖x i‖ - a| ≤ δ) →
      (∀ i j, i ≠ j → 2 - δ ≤ dist (x i) (x j)) → n ≤ sphericalCodeNumber d a := by
  let M := sphericalCodeNumber d a
  have hno : ¬ ∃ y : Fin (M+1) → EuclideanSpace ℝ (Fin d), ClosedCode (Metric.sphere 0 a) 2 y := by
    rintro ⟨y, hy⟩
    exact Nat.not_succ_le_self M ((sphericalCodeNumber_spec d a).2 hy)
  by_cases hm : 1 ≤ M
  · obtain ⟨c,hc,hgap⟩ := compact_closedCode_gap (isCompact_sphere 0 a) (by omega : 2 ≤ M+1) hno
    let δ := min (a/2) ((2-c)/3)
    have hp : 0 < δ := lt_min (by positivity) (by linarith)
    have hδ : δ < a := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨δ,hp,fun n x hx hd => ?_⟩
    by_contra! hn
    let e := Fin.castLE (show M+1 ≤ n from hn)
    choose y hy hdist using (fun i => radial_normalize hδ (hx (e i)))
    apply hgap
    refine ⟨y,hy,fun i j hij => ?_⟩
    have h1 := hd (e i) (e j) (fun he => hij (Fin.castLE_injective _ he))
    have htt := dist_triangle (x (e i)) (y i) (x (e j))
    have htt' := dist_triangle_right (y i) (x (e j)) (y j)
    linarith only [h1,htt,htt',hdist i,hdist j,show δ ≤ (2-c)/3 from min_le_right _ _]
  · refine ⟨a/2,by positivity,fun n x hx _ => ?_⟩
    by_contra! hn
    let i : Fin n := ⟨0,by omega⟩
    obtain ⟨y,hy,_⟩ := radial_normalize (by linarith : a/2 < a) (hx i)
    have h1 : 1 ≤ M := (sphericalCodeNumber_spec d a).2 (f := fun _ : Fin 1 => y)
      ⟨fun _ => hy,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    exact hm h1

/-- If no pair of substantial cells has an intermediate distance,
all cells split into at most the spherical code number of small clusters. -/
theorem gap_cluster_partition (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ε ≤ δ →
    ∀ {I : Type} [Fintype I] (x : I → EuclideanSpace ℝ (Fin d)),
      (∀ i, |‖x i‖ - a| ≤ δ) →
      (∀ i j, dist (x i) (x j) < ε ∨ 2 - ε ≤ dist (x i) (x j)) →
      ∃ n ≤ sphericalCodeNumber d a, ∃ label : I → Fin n,
        Function.Surjective label ∧ ∀ i j, label i = label j ↔ dist (x i) (x j) < ε := by
  classical
  obtain ⟨r,hr,hr'⟩ := annular_code_bound d ha
  refine ⟨min r (2/3), lt_min hr (by norm_num), ?_⟩
  intro ε hε h I _ x hx hd
  have h₁ := (le_min_iff.mp h).1
  have h₂ := (le_min_iff.mp h).2
  let s : Setoid I := {
    r := fun i j => dist (x i) (x j) < ε
    iseqv := {
      refl := fun i => by simpa using hε
      symm := fun {i j} h => by rwa [dist_comm]
      trans := fun {i j k} hij hjk => (hd i k).resolve_right fun hfar => by
        linarith only [hij,hjk,hfar,h₂,dist_triangle (x i) (x j) (x k)] } }
  let Q := Quotient s
  letI : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let label : I → Fin (Fintype.card Q) := fun i => e (Quotient.mk s i)
  have he (i j) : label i = label j ↔ dist (x i) (x j) < ε := by
    exact e.injective.eq_iff.trans Quotient.eq
  have hs : Function.Surjective label := by
    intro k
    obtain ⟨q,rfl⟩ := e.surjective k
    obtain ⟨i,rfl⟩ := Quotient.exists_rep q
    exact ⟨i,rfl⟩
  refine ⟨Fintype.card Q,?_,label,hs,he⟩
  choose rep hrep using hs
  apply hr' _ (fun k => x (rep k)) (fun i => (hx _).trans (min_le_left _ _))
  intro i j hij
  have hne : label (rep i) ≠ label (rep j) := by rwa [hrep,hrep]
  exact (sub_le_sub_left h₁ 2).trans ((hd _ _).resolve_left (mt (he _ _).mpr hne))

#print axioms gap_cluster_partition
end Journal.Gaussian
