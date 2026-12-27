import Network.CurveCodes
import Network.CurveInformation
import Network.FormatAtlasRates

namespace Network
open Set Filter MeasureTheory
open scoped _root_.Topology
noncomputable section
set_option maxHeartbeats 850000

variable {s : ℕ} (S : SideInfo s)

def curveLinearRates : Set ℝ :=
  {r | ∃ d b : ℕ, 0 < d ∧ ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g ∧ r = (b:ℝ)/d}

def curveLinearInf : ℝ := sInf (curveLinearRates S)

private theorem curveLinearRates_nonempty : (curveLinearRates S).Nonempty := by
  let coord : Block 1 →ₗ[ℝ] ℝ := LinearMap.proj (0 : Fin 1)
  let g : GraphLinearIndexCode S 1 s :=
    ⟨LinearMap.pi fun i : Fin s => coord.comp (LinearMap.proj i),
      fun i => LinearMap.pi fun _ : Fin 1 => (LinearMap.proj i : Block s →ₗ[ℝ] ℝ).comp
        (LinearMap.fst ℝ _ _)⟩
  refine ⟨(s:ℝ)/1,1,s,by decide,g,?_,rfl⟩
  intro x i
  funext j
  exact congrArg (x i) (Subsingleton.elim (0 : Fin 1) j)

private theorem curveLinearRates_bdd : BddBelow (curveLinearRates S) := by
  refine ⟨0,?_⟩
  rintro r ⟨d,b,hd,g,hg,rfl⟩
  positivity

inductive CurveCriterion
  | aeExact
  | blockSuccess

def CurveMeets (mode : CurveCriterion) {m : ℕ} (a : Fin m → ℝ) {L : CurveOminimal}
    (d b : ℕ → ℕ) (f : ∀ n, CurveCode L S m (d n) (b n)) : Prop :=
  match mode with
  | .aeExact => ∀ n, ∀ᵐ x ∂curveJoint a s (d n), x ∈ curveWin (f n).f
  | .blockSuccess => Tendsto (fun n => (curveJoint a s (d n)).real (curveWin (f n).f)ᶜ) atTop (𝓝 0)

def CurveRateLimits (mode : CurveCriterion) {m : ℕ} (a : Fin m → ℝ) (L : CurveOminimal) : Set ℝ :=
  {r | ∃ (d b : ℕ → ℕ) (f : ∀ n, CurveCode L S m (d n) (b n)) (lim : ℝ),
    (∀ n, 0 < d n) ∧ Tendsto d atTop atTop ∧ Tendsto (fun n => (b n:ℝ)/d n) atTop (𝓝 lim) ∧
      lim ≤ r ∧ CurveMeets S mode a d b f}

def CurveRateRegion (mode : CurveCriterion) {m : ℕ} (a : Fin m → ℝ) (L : CurveOminimal) : Set ℝ :=
  closure (CurveRateLimits S mode a L)

private theorem meets_of_ae (mode : CurveCriterion) {m : ℕ} (a : Fin m → ℝ) {L : CurveOminimal}
    (d b : ℕ → ℕ) (f : ∀ n, CurveCode L S m (d n) (b n))
    (h : ∀ n, ∀ᵐ x ∂curveJoint a s (d n), x ∈ curveWin (f n).f) : CurveMeets S mode a d b f := by
  cases mode
  · exact h
  · have he (n) : (curveJoint a s (d n)).real (curveWin (f n).f)ᶜ = 0 := by
      have hz : curveJoint a s (d n) (curveWin (f n).f)ᶜ = 0 := ae_iff.mp (h n)
      rw [measureReal_def,hz,ENNReal.toReal_zero]
    simp only [CurveMeets,he,tendsto_const_nhds]

private theorem positive_of_meets (mode : CurveCriterion) {m : ℕ} (a : Fin m → ℝ) {L : CurveOminimal}
    (d b : ℕ → ℕ) (f : ∀ n, CurveCode L S m (d n) (b n))
    (h : CurveMeets S mode a d b f) : ∀ᶠ n in atTop, curveJoint a s (d n) (curveWin (f n).f) ≠ 0 := by
  cases mode with
  | aeExact =>
    apply Eventually.of_forall
    intro n
    have hOne := (prob_compl_eq_zero_iff (curveWin_measurable (f n))).mp (ae_iff.mp (h n))
    rw [hOne]
    exact one_ne_zero
  | blockSuccess =>
    filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
    intro hz
    have he := measure_compl (curveWin_measurable (f n)) (measure_ne_top _ _)
      (μ := curveJoint a s (d n))
    rw [hz,measure_univ,tsub_zero] at he
    rw [measureReal_def,he,ENNReal.toReal_one] at hn
    exact (lt_irrefl _) hn

private theorem region_of_linear (mode : CurveCriterion) {m : ℕ} (a : Fin m → ℝ)
    (L : CurveOminimal) (k : ℕ) (hk : 0 < k)
    (lower : ∀ {d b} (f : CurveCode L S m d b), curveJoint a s d (curveWin f.f) ≠ 0 →
      ∃ g : GraphLinearIndexCode S (d*k) b, GraphLinearExact g)
    (upper : ∀ {d b} (g : GraphLinearIndexCode S (d*k) b), GraphLinearExact g →
      ∃ f : CurveCode L S m d b, ∀ᵐ x ∂curveJoint a s d, x ∈ curveWin f.f) :
    CurveRateRegion S mode a L = Ici ((k:ℝ) * curveLinearInf S) := by
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  apply le_antisymm
  · apply closure_minimal _ isClosed_Ici
    rintro r ⟨d,b,f,lim,hd,ht,hl,hlr,h⟩
    apply le_trans _ hlr
    apply ge_of_tendsto hl
    filter_upwards [positive_of_meets S mode a d b f h] with n hn
    obtain ⟨g,hg⟩ := lower (f n) hn
    have hinf := csInf_le (curveLinearRates_bdd S) ⟨d n*k,b n,Nat.mul_pos (hd n) hk,g,hg,rfl⟩
    have hdn : 0 < (d n:ℝ) := by exact_mod_cast hd n
    have hsize : (0:ℝ) < ((d n*k : ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hd n) hk
    apply (le_div_iff₀ hdn).mpr
    have hh := (le_div_iff₀ hsize).mp hinf
    simpa only [curveLinearInf,Nat.cast_mul,mul_left_comm,mul_comm,mul_assoc] using hh
  · rw [← closure_Ioi]
    apply closure_mono
    intro r hr
    change (k:ℝ) * curveLinearInf S < r at hr
    have hstrict : curveLinearInf S < r/(k:ℝ) := (lt_div_iff₀ hkr).mpr (by
      simpa only [mul_comm] using hr)
    obtain ⟨_,⟨d,b,hd,g,hg,rfl⟩,hnear⟩ := exists_lt_of_csInf_lt (curveLinearRates_nonempty S) hstrict
    let D (n : ℕ) := (n+1)*d
    let B (n : ℕ) := ((n+1)*k)*b
    have hrep (n : ℕ) : ∃ g : GraphLinearIndexCode S (D n*k) (B n), GraphLinearExact g := by
      have he : ((n+1)*k)*d = D n*k := by
        dsimp [D]
        rw [Nat.mul_assoc,Nat.mul_comm k d,← Nat.mul_assoc]
      rw [← he]
      exact format_linear_parallel g hg ((n+1)*k)
    choose g hg using hrep
    choose f hf using fun n => upper (g n) (hg n)
    have hD (n : ℕ) : 0 < D n := Nat.mul_pos (by omega) hd
    refine ⟨D,B,f,(k:ℝ)*((b:ℝ)/d),hD,?_,?_,?_,meets_of_ae S mode a D B f hf⟩
    · exact tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ hd)) tendsto_id
    · apply tendsto_const_nhds.congr
      intro n
      have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have hn : (n:ℝ)+1 ≠ 0 := by positivity
      dsimp [D,B]
      push_cast
      field_simp
    · exact (by simpa only [mul_comm] using (lt_div_iff₀ hkr).mp hnear : (k:ℝ)*((b:ℝ)/d) < r).le

theorem curve_semialgebraic_region (L : CurveSemialgebraic) (mode : CurveCriterion)
    {m : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a) :
    CurveRateRegion S mode a L.geom = Ici (((m+1 : ℕ):ℝ) * curveLinearInf S) :=
  region_of_linear S mode a L.geom (m+1) (Nat.succ_pos _) (curve_semialgebraic_converse L a ha)
    (fun g hg => ⟨curveLiftRawCode L.geom g,curveLiftRaw_exact L.geom a g hg⟩)

theorem curve_restricted_analytic_region (L : CurveRestrictedAnalytic) (mode : CurveCriterion)
    {m : ℕ} (a : Fin m → ℝ) : CurveRateRegion S mode a L.geom = Ici (curveLinearInf S) := by
  have e := region_of_linear S mode a L.geom 1 (by decide)
    (fun f hf => by rw [Nat.mul_one]; exact curve_analytic_converse L a f hf)
    (fun {d b} g hg => by
      have h : ∃ f : CurveCode L.geom S m (d*1) b, ∀ᵐ x ∂curveJoint a s (d*1), x ∈ curveWin f.f :=
        ⟨curveLiftAnalyticCode L a g,curveLiftAnalytic_exact L a g hg⟩
      rwa [Nat.mul_one] at h)
  simpa using e

end
#print axioms curve_semialgebraic_region
#print axioms curve_restricted_analytic_region
end Network
