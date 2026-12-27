import Network.Packing
import Network.SeparatedTree
import Network.DiscreteRates
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Network

open Set Filter
open scoped _root_.Topology

variable {s n : ℕ} (G : Topology s n)

private theorem log2_power_le {p q a b : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (a : ℝ) * Real.logb 2 p ≤ (b : ℝ) * Real.logb 2 q) : p^a ≤ q^b := by
  have h' := (Real.logb_le_logb (b := 2) (by norm_num)
    (show (0 : ℝ) < (p : ℝ)^a by positivity)
    (show (0 : ℝ) < (q : ℝ)^b by positivity)).mp (by simpa only [Real.logb_pow] using h)
  exact_mod_cast h'

private theorem rounded_tendsto {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (ht₀ : ∀ j, 0 < t j) {N a E : ℝ} (hN : 0 < N) (k : ℕ → ℕ)
    (hk : ∀ j, |(k j : ℝ) - a*t j| ≤ E) :
    Tendsto (fun j => (k j : ℝ)/(N*t j)) atTop (𝓝 (a/N)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht' := ht.const_mul_atTop hN
  have hlim : Tendsto (fun j => E/(N*t j)) atTop (𝓝 0) := ht'.const_div_atTop E
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hlim
  rw [Real.dist_eq]
  rw [show (k j : ℝ)/(N*t j) - a/N = ((k j : ℝ) - a*t j)/(N*t j) by
    field_simp [hN.ne', (ht₀ j).ne']]
  rw [abs_div, abs_of_pos (mul_pos hN (ht₀ j))]
  exact div_le_div_of_nonneg_right (hk j) (mul_pos hN (ht₀ j)).le

private theorem quantizer_ratio_bound {Z R r : ℝ} (hZ : 1 ≤ Z) (hr : 0 < r) (hR : r ≤ R) :
    let η := r/(4*Z)
    let m := ⌈Z*(R+η)/η⌉₊
    (↑(2*m+1) : ℝ) ≤ (8*Z^2+2*Z+3)*(R/r) := by
  dsimp only
  let η := r/(4*Z)
  have hZ₀ : 0 < Z := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hR₀ : 0 < R := hr.trans_le hR
  have hratio : 1 ≤ R/r := (le_div_iff₀ hr).mpr (by simpa using hR)
  have hEq : Z*(R+η)/η = 4*Z^2*(R/r)+Z := by
    dsimp [η]
    field_simp [hr.ne', hZ₀.ne']
  have hm := Nat.ceil_lt_add_one (by positivity : 0 ≤ Z*(R+η)/η)
  rw [hEq] at hm
  push_cast
  change 2 * (⌈Z*(R+η)/η⌉₊ : ℝ) + 1 ≤ _
  rw [hEq]
  have hlin := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2*Z+3 by positivity)
  ring_nf at hm hlin ⊢
  linarith only [hm, hlin]

set_option maxHeartbeats 1800000 in
/-- For any exponent below Assouad dimension, one finite exact analog code gives
    a point in the closed binary zero-error region, scaling only source rates. -/
theorem finite_analog_assouad_lower {K : Set ℝ} (hK : IsCompact K)
    {u : ℝ} (hu₀ : 0 ≤ u) (hu : u < assouadDim K)
    {d : Fin s → ℕ} {b : Fin n → ℕ} {L : Fin n → NNReal}
    (f : Analog G d b) (hf : Exact G K f) (hL : Gains G L f)
    {N : ℝ} (hN : 0 < N) :
    scaleSource G u (normalized G d b N) ∈ DiscreteRegion G := by
  classical
  let M : ℝ := 1 + ∑ v, 2*(L v : ℝ)
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hLM (v : Fin n) : 2*(L v : ℝ) ≤ M :=
    (Finset.single_le_sum (fun i _ => show 0 ≤ 2*(L i : ℝ) by positivity)
      (Finset.mem_univ v)).trans (le_add_of_nonneg_left zero_le_one)
  let Z := M ^ n
  have hZ : 1 ≤ Z := one_le_pow₀ hM
  let C := 8*Z^2+2*Z+3
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg Z]
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  choose x hx R r hr hR hB T hT hcount hsep using fun j : ℕ =>
    assouad_large_packing hK hu₀ hu (↑j+2) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  let ratio (j : ℕ) := R j / r j
  let t (j : ℕ) := Real.logb 2 (ratio j)
  have hratio (j : ℕ) : 1 < ratio j := by linarith [hB j]
  have hratio₀ (j : ℕ) : 0 < ratio j := zero_lt_one.trans (hratio j)
  have ht₀ (j : ℕ) : 0 < t j := Real.logb_pos (by norm_num) (hratio j)
  have hratlim : Tendsto ratio atTop atTop := by
    refine tendsto_atTop_mono (fun j => (hB j)) ?_
    exact tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have ht : Tendsto t atTop atTop := by
    dsimp [t, Real.logb]
    exact (Real.tendsto_log_atTop.comp hratlim).atTop_div_const (Real.log_pos (by norm_num))
  let ℓ (j : ℕ) (i : Fin s) := ⌊(u * d i) * t j⌋₊
  let B (j : ℕ) (v : Fin n) := ⌈(b v : ℝ) * Real.logb 2 (C * ratio j)⌉₊
  have hlog : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hsource₀ (j : ℕ) (i : Fin s) : 0 ≤ (u*d i)*t j :=
    mul_nonneg (mul_nonneg hu₀ (Nat.cast_nonneg _)) (ht₀ j).le
  have hc (j : ℕ) : normalized G (ℓ j) (B j) (N*t j) ∈ DiscreteRates G := by
    let p := (T j).card
    have hp : 0 < p := by
      exact_mod_cast (Real.rpow_pos_of_pos (hratio₀ j) u).trans_le (hcount j)
    let : NeZero p := ⟨hp.ne'⟩
    let a (i : Fin p) := ((T j).equivFin.symm i).val
    have ha (i : Fin p) : a i ∈ K := (hT j ((T j).equivFin.symm i).property).1
    have haR (i : Fin p) : dist (a i) (x j) ≤ R j :=
      (hT j ((T j).equivFin.symm i).property).2
    have hs (i l : Fin p) (h : i ≠ l) : r j ≤ dist (a i) (a l) :=
      (hsep j _ ((T j).equivFin.symm i).property _ ((T j).equivFin.symm l).property
        (fun hh => h ((T j).equivFin.symm.injective (Subtype.ext hh)))).le
    obtain ⟨g, hg⟩ := analog_to_discrete G f hf hL a (hr j) ((hr j).le.trans (hR j).le)
      hs ha haR hM hLM
    let m := ⌈Z*(R j + r j/(4*Z))/(r j/(4*Z))⌉₊
    have hq : 0 < 2*m+1 := by omega
    let : NeZero (2*m+1) := ⟨hq.ne'⟩
    have hs' (i : Fin s) : 2^ℓ j i ≤ p^d i := by
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (Real.rpow_pos_of_pos (hratio₀ j) u) (hcount j)
      rw [Real.logb_rpow_eq_mul_logb_of_pos (hratio₀ j)] at hl
      apply log2_power_le (by omega : 0 < 2) hp
      rw [hlog, mul_one]
      calc
        _ ≤ (u*d i)*t j := Nat.floor_le (hsource₀ j i)
        _ = (d i : ℝ)*(u*t j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    have hb (v : Fin n) : (2*m+1)^b v ≤ 2^B j v := by
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (show (0 : ℝ) < ↑(2*m+1) by exact_mod_cast hq)
        (quantizer_ratio_bound hZ (hr j) (hR j).le)
      apply log2_power_le hq (by omega : 0 < 2)
      rw [hlog, mul_one]
      exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (Nat.le_ceil _)
    obtain ⟨F, hF⟩ := discrete_resize G (d' := ℓ j) (b' := B j) g hg hs' (fun v _ => hb v)
    exact ⟨ℓ j, B j, N*t j, mul_pos hN (ht₀ j), F, hF, rfl⟩
  apply mem_closure_of_tendsto (b := atTop) (f := fun j => normalized G (ℓ j) (B j) (N*t j))
  · apply Tendsto.prodMk_nhds
    · apply tendsto_pi_nhds.mpr
      intro i
      have h := rounded_tendsto ht ht₀ hN (fun j => ℓ j i)
        (E := 1) (a := u*d i) fun j =>
          Nat.abs_floor_sub_le (hsource₀ j i)
      simpa only [normalized, scaleSource, mul_div_assoc] using h
    · apply tendsto_pi_nhds.mpr
      intro v
      apply rounded_tendsto ht ht₀ hN (fun j => B j v.val)
        (E := (b v.val : ℝ)*Real.logb 2 C+1)
      intro j
      have hh := Real.logb_mul (b := 2) hC₀.ne' (hratio₀ j).ne'
      have harg : (b v.val : ℝ)*Real.logb 2 (C*ratio j) =
          (b v.val : ℝ)*t j + (b v.val : ℝ)*Real.logb 2 C := by rw [hh]; dsimp [t]; ring
      have hshift : 0 ≤ (b v.val : ℝ)*Real.logb 2 C :=
        mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hC)
      have hpos : 0 ≤ (b v.val : ℝ)*Real.logb 2 (C*ratio j) := by
        rw [harg]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ht₀ j).le) hshift
      have hlo := Nat.le_ceil ((b v.val : ℝ)*Real.logb 2 (C*ratio j))
      have hhi := Nat.ceil_lt_add_one hpos
      change |(⌈(b v.val : ℝ)*Real.logb 2 (C*ratio j)⌉₊ : ℝ) - (b v.val : ℝ)*t j| ≤ _
      rw [abs_le]
      rw [harg] at hlo hhi ⊢
      constructor <;> linarith
  · exact Eventually.of_forall hc

#print axioms Network.finite_analog_assouad_lower

private theorem compatible_radix {K : Set ℝ} (hK : IsCompact K) {v : ℝ}
    (hv : assouadDim K < v) (hv₁ : v < 1) :
    ∃ (p M : ℕ) (ρ : ℝ), 0 < p ∧ 1 < M ∧ 0 < ρ ∧ ρ < 1 ∧
      ((M : ℝ) / (1-ρ)) * ρ ≤ 1/2 ∧ (p : ℝ) ≤ (M : ℝ)^v ∧
      Nonempty (SourceDigits K p ρ) := by
  let u := (assouadDim K + v)/2
  have huu : assouadDim K < u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u]; linarith
  obtain ⟨hu₀, hcover⟩ := assouad_cover_above huu
  obtain ⟨A, D, hA, hD, htree⟩ :=
    separated_source_digits hK hu₀ (huv.trans hv₁) hcover
  let C := A*(12*D)^u
  have hC : 0 ≤ C := by positivity
  have hlim : Tendsto (fun k : ℕ => (k : ℝ)^(v-u)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr huv)).comp tendsto_natCast_atTop_atTop
  have hEventually : ∀ᶠ M : ℕ in atTop, 2 ≤ M ∧ C+1 ≤ (M : ℝ)^(v-u) :=
    (eventually_ge_atTop 2).and (hlim.eventually_ge_atTop (C+1))
  obtain ⟨M, hM, hMU⟩ := hEventually.exists
  let ρ := 1/(4*(M : ℝ))
  have hM' : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ ≤ 1/4 := by
    dsimp [ρ]
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    linarith
  have hρ₁ : ρ < 1 := hρ'.trans_lt (by norm_num)
  let p := max 1 ⌈A*(3*D/ρ)^u⌉₊
  refine ⟨p, M, ρ, zero_lt_one.trans_le (le_max_left _ _), by omega, hρ, hρ₁, ?_, ?_,
    htree ρ hρ hρ₁⟩
  · have he : (M : ℝ)*ρ = 1/4 := by dsimp [ρ]; field_simp
    rw [div_mul_eq_mul_div, he]
    apply (div_le_iff₀ (sub_pos.mpr hρ₁)).mpr
    linarith
  · have hpow := Real.one_le_rpow hM'.le hu₀
    have hr : 3*D/ρ = (12*D)*(M : ℝ) := by
      dsimp [ρ]
      field_simp
      ring
    have hbase : A*(3*D/ρ)^u = C*(M : ℝ)^u := by
      dsimp [C]
      rw [hr, Real.mul_rpow (by positivity : 0 ≤ 12*D) (Nat.cast_nonneg M), mul_assoc]
    have hc₀ : 0 ≤ A*(3*D/ρ)^u := by positivity
    have hpc : (p : ℝ) ≤ A*(3*D/ρ)^u+1 := by
      dsimp [p]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (Nat.ceil_lt_add_one hc₀).le
    calc
      _ ≤ C*(M : ℝ)^u + 1 := hpc.trans_eq (by rw [hbase])
      _ ≤ (C+1)*(M : ℝ)^u := by rw [add_mul, one_mul]; linarith
      _ ≤ (M : ℝ)^(v-u)*(M : ℝ)^u :=
        mul_le_mul_of_nonneg_right hMU (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans hM')]; ring_nf

set_option maxHeartbeats 1800000 in
/-- A finite binary zero-error rate lifts to an exact analog rate at any strictly
    larger scaling exponent below one. The scalar radix is fixed before replication. -/
theorem finite_discrete_assouad_upper {K : Set ℝ} (hK : IsCompact K) {v : ℝ}
    (hv : assouadDim K < v) (hv₀ : 0 < v) (hv₁ : v < 1)
    {d : Fin s → ℕ} {b : Fin n → ℕ} (f : Discrete G d b 2 2) (hf : ZeroError G f)
    {N : ℝ} (hN : 0 < N) :
    scaleSource G v⁻¹ (normalized G d b N) ∈ ExactRegion G K := by
  obtain ⟨p, M, ρ, hp, hM, hρ, hρ₁, hsep, hpow, ⟨T⟩⟩ := compatible_radix hK hv hv₁
  let : NeZero p := ⟨hp.ne'⟩
  let Z := Real.logb 2 M
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hZ : 0 < Z := Real.logb_pos (by norm_num) hM'
  have hlog : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hlogp : Real.logb 2 (p : ℝ) ≤ v*Z := by
    have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) (show (0 : ℝ) < p by exact_mod_cast hp) hpow
    simpa only [Real.logb_rpow_eq_mul_logb_of_pos (zero_lt_one.trans hM'), Z] using hh
  let k (j : ℕ) := j+1
  let t (j : ℕ) := (k j : ℝ)/Z
  let a (j : ℕ) (i : Fin s) := ⌊(v⁻¹*d i)*t j⌋₊
  let c (j : ℕ) (w : Fin n) := ⌈(b w : ℝ)*t j⌉₊
  have hk (j : ℕ) : (0 : ℝ) < k j := by dsimp [k]; positivity
  have ht₀ (j : ℕ) : 0 < t j := div_pos (hk j) hZ
  have ht : Tendsto t atTop atTop := by
    have hcast : Tendsto (fun j : ℕ => (k j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact hcast.atTop_div_const hZ
  have ha₀ (j : ℕ) (i : Fin s) : 0 ≤ (v⁻¹ * d i) * t j :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hv₀.le) (Nat.cast_nonneg _)) (ht₀ j).le
  have hc₀ (j : ℕ) (w : Fin n) : 0 ≤ (b w : ℝ) * t j :=
    mul_nonneg (Nat.cast_nonneg _) (ht₀ j).le
  have hslot (j : ℕ) : t j * Z = (k j : ℝ) := div_mul_cancel₀ _ hZ.ne'
  have hfinite (j : ℕ) : normalized G (a j) (c j) (N*t j) ∈ ExactLimits G K := by
    have hs (i : Fin s) : p ^ a j i ≤ 2 ^ (k j*d i) := by
      apply log2_power_le hp (by omega : 0 < 2)
      rw [hlog, mul_one, Nat.cast_mul]
      calc
        _ ≤ (a j i : ℝ) * (v*Z) := mul_le_mul_of_nonneg_left hlogp (Nat.cast_nonneg _)
        _ ≤ ((v⁻¹*d i)*t j)*(v*Z) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (ha₀ j i)) (mul_nonneg hv₀.le hZ.le)
        _ = _ := by
          rw [show ((v⁻¹*(d i : ℝ))*t j)*(v*Z) =
            (v⁻¹*v)*((t j*Z)*d i) by ring, inv_mul_cancel₀ hv₀.ne', one_mul, hslot]
    have hw (w : Fin n) : 2 ^ (k j*b w) ≤ M ^ c j w := by
      apply log2_power_le (by omega : 0 < 2) (by omega : 0 < M)
      rw [hlog, mul_one, Nat.cast_mul]
      calc
        _ = ((b w : ℝ)*t j)*Z := by rw [mul_assoc, hslot, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hZ.le
    obtain ⟨g, hg⟩ := discrete_resize G (discreteParallel G f (k j))
      (discreteParallel_exact G f hf (k j)) hs (fun w _ => hw w)
    obtain ⟨F, hF, hFL⟩ := discrete_to_analog G hρ hρ₁ hsep T g hg
    exact finite_exact_mem_limits G F hF hFL (mul_pos hN (ht₀ j))
  apply mem_closure_of_tendsto (b := atTop) (f := fun j => normalized G (a j) (c j) (N*t j))
  · apply Tendsto.prodMk_nhds
    · apply tendsto_pi_nhds.mpr
      intro i
      have h := rounded_tendsto ht ht₀ hN (fun j => a j i)
        (E := 1) (a := v⁻¹*d i) fun j => Nat.abs_floor_sub_le (ha₀ j i)
      simpa only [normalized, scaleSource, mul_div_assoc] using h
    · apply tendsto_pi_nhds.mpr
      intro w
      apply rounded_tendsto ht ht₀ hN (fun j => c j w.val) (E := 1)
      intro j
      have hh := Nat.ceil_lt_add_one (hc₀ j w.val)
      have hl := Nat.le_ceil ((b w.val : ℝ)*t j)
      change |(⌈(b w.val : ℝ)*t j⌉₊ : ℝ) - (b w.val : ℝ)*t j| ≤ 1
      rw [abs_le]
      constructor <;> linarith
  · exact Eventually.of_forall hfinite

#print axioms Network.finite_discrete_assouad_upper

theorem continuous_scaleSource_parameter (z : Rate G) :
    Continuous (fun a : ℝ => scaleSource G a z) :=
  (continuous_pi fun _ => continuous_id.mul continuous_const).prodMk continuous_const

/-- Manuscript 607, Theorem 1, first clause for compact scalar supports on a finite DAG.
    Both closed regions use independent source blocks. The analog gain is uniform
    along each realizing sequence, with closure outside that quantifier. -/
theorem assouad_subcritical_region {K : Set ℝ} (hK : IsCompact K)
    (hα₀ : 0 < assouadDim K) (hα₁ : assouadDim K < 1) :
    ExactRegion G K = (scaleSource G (assouadDim K)) ⁻¹' DiscreteRegion G := by
  let α := assouadDim K
  have hDiscClosed : IsClosed (DiscreteRegion G) := isClosed_closure
  have hExactClosed : IsClosed (ExactRegion G K) := isClosed_closure
  apply le_antisymm
  · apply closure_minimal _ (hDiscClosed.preimage (continuous_scaleSource G α))
    rintro z ⟨d, b, N, L, hN, _, hf, hz⟩
    change scaleSource G α z ∈ DiscreteRegion G
    have hbelow : MapsTo (fun a => scaleSource G a z) (Ioo 0 α) (DiscreteRegion G) := by
      intro a ha
      apply hDiscClosed.mem_of_tendsto ((continuous_scaleSource G a).continuousAt.tendsto.comp hz)
      apply Eventually.of_forall
      intro j
      obtain ⟨f, he, hL⟩ := hf j
      exact finite_analog_assouad_lower G hK ha.1.le ha.2 f he hL (hN j)
    have hmem : α ∈ closure (Ioo 0 α) := by
      rw [closure_Ioo hα₀.ne]
      exact ⟨hα₀.le, le_rfl⟩
    simpa only [hDiscClosed.closure_eq] using
      (hbelow.closure (continuous_scaleSource_parameter G z)) hmem
  · have hp : MapsTo (scaleSource G α⁻¹) (DiscreteRates G) (ExactRegion G K) := by
      rintro z ⟨d,b,N,hN,f,hf,rfl⟩
      have habove : MapsTo (fun a : ℝ => scaleSource G a⁻¹ (normalized G d b N))
          (Ioo α 1) (ExactRegion G K) := fun a ha =>
        finite_discrete_assouad_upper G hK ha.1 (hα₀.trans ha.1) ha.2 f hf hN
      have hmem : α ∈ closure (Ioo α 1) := by
        rw [closure_Ioo hα₁.ne]
        exact ⟨le_rfl, hα₁.le⟩
      have hc : ContinuousAt (fun a : ℝ => scaleSource G a⁻¹ (normalized G d b N)) α :=
        (continuous_scaleSource_parameter G (normalized G d b N)).continuousAt.comp
          (continuous_id.continuousAt.inv₀ hα₀.ne')
      simpa only [hExactClosed.closure_eq] using hc.continuousWithinAt.mem_closure hmem habove
    intro z hz
    have hh := (hp.closure (continuous_scaleSource G α⁻¹)) hz
    rw [hExactClosed.closure_eq, scaleSource_mul G z α⁻¹ α,
      inv_mul_cancel₀ hα₀.ne', scaleSource_one G z] at hh
    exact hh

#print axioms Network.assouad_subcritical_region

end Network
