import Network.DecoderOnly
import Network.Digits
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

noncomputable def prefixIndex (B j : ℕ) (x : ℝ) : ℕ :=
  min (B^j-1) ⌊(B : ℝ)^j*x⌋₊

theorem prefixIndex_zero (B : ℕ) (x : ℝ) : prefixIndex B 0 x = 0 := by
  simp [prefixIndex]

theorem prefixIndex_of_lt_one {B : ℕ} (hB : 0 < B) (j : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx : x < 1) :
    prefixIndex B j x = ⌊(B : ℝ)^j*x⌋₊ := by
  have hp : (0 : ℝ) < (B : ℝ)^j := pow_pos (by exact_mod_cast hB) _
  have h : ⌊(B : ℝ)^j*x⌋₊ < B^j := (Nat.floor_lt (mul_nonneg hp.le hx₀)).mpr
    (by push_cast; nlinarith [mul_lt_mul_of_pos_left hx hp])
  exact min_eq_right (by omega)

theorem prefixIndex_one (B j : ℕ) : prefixIndex B j 1 = B^j-1 := by
  simp only [prefixIndex, mul_one, ← Nat.cast_pow, Nat.floor_natCast, min_eq_left (Nat.sub_le ..)]

theorem prefixIndex_bounds {B : ℕ} (hB : 0 < B) (j : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (prefixIndex B j x : ℝ) ≤ (B : ℝ)^j*x ∧
      (B : ℝ)^j*x ≤ (prefixIndex B j x : ℝ)+1 := by
  rcases hx.2.lt_or_eq with h | rfl
  · rw [prefixIndex_of_lt_one hB j hx.1 h]
    exact ⟨Nat.floor_le (mul_nonneg (by positivity) hx.1), (Nat.lt_floor_add_one _).le⟩
  · have he : (B^j-1)+1 = B^j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.pow_pos hB).ne')
    have he' : (↑(B^j-1) : ℝ)+1 = (B : ℝ)^j := by exact_mod_cast he
    rw [prefixIndex_one, mul_one]
    constructor <;> linarith

theorem prefixIndex_div {B : ℕ} (hB : 0 < B) (j : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    prefixIndex B (j+1) x / B = prefixIndex B j x := by
  rcases hx.2.lt_or_eq with h | rfl
  · rw [prefixIndex_of_lt_one hB (j+1) hx.1 h, prefixIndex_of_lt_one hB j hx.1 h,
      ← Nat.floor_div_natCast]
    congr 1
    rw [pow_succ]
    field_simp
  · rw [prefixIndex_one, prefixIndex_one]
    have hp : 0 < B^j := Nat.pow_pos hB
    apply Nat.div_eq_of_lt_le
    · rw [pow_succ, Nat.sub_mul]
      simp only [one_mul]
      omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ B^j), ← pow_succ]
      exact Nat.sub_lt (Nat.pow_pos hB) (by omega)

def prefixParity (N : ℕ) : Fin 2 := ⟨N % 2, Nat.mod_lt _ (by omega)⟩

noncomputable def intervalDigit (B : ℕ) [NeZero B] (j : ℕ) (x : ℝ) : Fin B :=
  ⟨prefixIndex B (j+1) x % B, Nat.mod_lt _ (NeZero.pos B)⟩

theorem prefix_of_digit {B : ℕ} [NeZero B] {j : ℕ} {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (h : prefixIndex B j x = prefixIndex B j y)
    (hD : intervalDigit B j x = intervalDigit B j y) :
    prefixIndex B (j+1) x = prefixIndex B (j+1) y := by
  have hDx := congrArg Fin.val hD
  change prefixIndex B (j+1) x % B = prefixIndex B (j+1) y % B at hDx
  calc
    _ = prefixIndex B (j+1) x % B + B * (prefixIndex B (j+1) x / B) := (Nat.mod_add_div _ _).symm
    _ = prefixIndex B (j+1) y % B + B * (prefixIndex B (j+1) y / B) := by
      rw [hDx, prefixIndex_div (NeZero.pos B) j hx, prefixIndex_div (NeZero.pos B) j hy, h]
    _ = _ := Nat.mod_add_div _ _

theorem prefix_dist {B : ℕ} (hB : 0 < B) {j : ℕ} {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (h : prefixIndex B j x = prefixIndex B j y) :
    dist x y ≤ ((B : ℝ)⁻¹)^j := by
  have hp : (0 : ℝ) < (B : ℝ)^j := pow_pos (by exact_mod_cast hB) _
  have hh := prefixIndex_bounds hB j hx
  rw [h] at hh
  have hh' := prefixIndex_bounds hB j hy
  rw [Real.dist_eq, inv_pow, ← one_div, le_div_iff₀ hp]
  rw [show |x-y| * (B : ℝ)^j = |(B : ℝ)^j*x-(B : ℝ)^j*y| by
    rw [← mul_sub, abs_mul, abs_of_pos hp, mul_comm]]
  exact abs_le.mpr ⟨by linarith [hh.1,hh'.2], by linarith [hh.2,hh'.1]⟩

/-- The parity metadata makes close side coordinates have the same exact prefix,
    including at interval endpoints and grid boundaries. -/
theorem prefix_parity_stable {B : ℕ} (hB : 0 < B) {j : ℕ} {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hd : dist x y < ((B : ℝ)⁻¹)^j)
    (hpar : prefixParity (prefixIndex B j x) = prefixParity (prefixIndex B j y)) :
    prefixIndex B j x = prefixIndex B j y := by
  have hp : (0 : ℝ) < (B : ℝ)^j := pow_pos (by exact_mod_cast hB) _
  rw [Real.dist_eq, inv_pow, ← one_div, lt_div_iff₀ hp] at hd
  rw [show |x-y| * (B : ℝ)^j = |(B : ℝ)^j*x-(B : ℝ)^j*y| by
    rw [← mul_sub, abs_mul, abs_of_pos hp, mul_comm], abs_lt] at hd
  have hh := prefixIndex_bounds hB j hx
  have hh' := prefixIndex_bounds hB j hy
  have h1 : (prefixIndex B j x : ℝ) < (prefixIndex B j y : ℝ) + 2 :=
    by linarith [hh.1,hh'.2,hd.2]
  have h2 : (prefixIndex B j y : ℝ) < (prefixIndex B j x : ℝ) + 2 :=
    by linarith [hh.2,hh'.1,hd.1]
  have h1' : prefixIndex B j x < prefixIndex B j y + 2 := by exact_mod_cast h1
  have h2' : prefixIndex B j y < prefixIndex B j x + 2 := by exact_mod_cast h2
  have hm := congrArg Fin.val hpar
  change prefixIndex B j x % 2 = prefixIndex B j y % 2 at hm
  omega

theorem measurable_prefixIndex (B j : ℕ) : Measurable (prefixIndex B j) :=
  (measurable_of_countable (min (B^j-1))).comp (Nat.measurable_floor.comp
    (measurable_const.mul measurable_id))

#print axioms Network.prefix_parity_stable

variable {s : ℕ} {S : SideInfo s} {d b : ℕ}

theorem index_extend_reached (send : (Fin s → Block d) → Block b) (L : NNReal)
    (h : ∀ (i : Fin s) (x y : Fin s → Block d), (∀ i k, x i k ∈ Icc 0 1) →
      (∀ i k, y i k ∈ Icc 0 1) →
      dist (x i) (y i) ≤ (L : ℝ) *
        dist ((send x, fun j : S i => x j)) ((send y, fun j : S i => y j))) :
    ∃ g : IndexCode S d b ℝ ℝ, g.send = send ∧ IndexExact (Icc 0 1) g ∧ DecoderGains g L := by
  classical
  let X := {x : Fin s → Block d // ∀ i k, x i k ∈ Icc 0 1}
  let input (i : Fin s) (x : X) : Block b × ((j : S i) → Block d) :=
    (send x.val, fun j => x.val j)
  let demand (i : Fin s) (z : Block b × ((j : S i) → Block d)) :=
    if hz : z ∈ range (input i) then (Classical.choose hz).val i else 0
  have he (i : Fin s) (x : X) : demand i (input i x) = x.val i := by
    have hx : input i x ∈ range (input i) := mem_range_self x
    have hc := Classical.choose_spec hx
    rw [show demand i (input i x) = (Classical.choose hx).val i from dite_eq_left hx]
    apply dist_le_zero.mp
    have hh := h i (Classical.choose hx).val x.val (Classical.choose hx).property x.property
    change dist _ _ ≤ (L : ℝ) * dist (input i (Classical.choose hx)) (input i x) at hh
    simpa [hc] using hh
  have hl (i : Fin s) : LipschitzOnWith L (demand i) (range (input i)) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [he, he]
    exact h i x.val y.val x.property y.property
  choose g hg hge using fun i => (hl i).extend_pi
  exact ⟨⟨send,g⟩, rfl, fun x hx i => (hge i (mem_range_self (⟨x,hx⟩ : X))).symm.trans
    (he i ⟨x,hx⟩), hg⟩

set_option maxHeartbeats 1800000 in
/-- Exact decoder-only achievability at a fixed base. The payload contains the
    discrete broadcast and one raw-prefix parity bit per source coordinate. -/
theorem decoder_only_digit_lift {B Q W c : ℕ} [NeZero B] [NeZero W]
    (hB : 1 < B) (hW : ((W : ℝ)/(1-((B : ℝ)⁻¹)))*((B : ℝ)⁻¹) ≤ 1/2)
    (f : IndexCode S d c (Fin B) (Fin Q)) (hf : IndexExact univ f)
    (hbits : Q^c * (2^d)^s ≤ W^b) :
    ∃ g : IndexCode S d b ℝ ℝ, IndexExact (Icc 0 1) g ∧ Measurable g.send ∧
      EncoderBound g ((W : ℝ)/(1-((B : ℝ)⁻¹))) ∧ DecoderGains g (2*B : ℕ) := by
  classical
  let X := Fin s → Block d
  let ρ := (B : ℝ)⁻¹
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  have hρ : 0 < ρ := inv_pos.mpr (zero_lt_one.trans hB')
  have hρ₁ : ρ < 1 := inv_lt_one_of_one_lt₀ hB'
  obtain ⟨pack⟩ : Nonempty ((Digits Q c × (Fin s → Digits 2 d)) ↪ Digits W b) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, digits_card] using hbits)
  let raw (x : X) (j : ℕ) (i : Fin s) (k : Fin d) := intervalDigit B j (x i k)
  let parity (x : X) (j : ℕ) (i : Fin s) (k : Fin d) := prefixParity (prefixIndex B (j+1) (x i k))
  let P (x : X) (j : ℕ) := pack (f.send (raw x j), parity x j)
  let send (x : X) (k : Fin b) := digitValue ρ fun j => P x j k
  have hgain (i : Fin s) (x y : X) (hx : ∀ i k, x i k ∈ Icc 0 1)
      (hy : ∀ i k, y i k ∈ Icc 0 1) :
      dist (x i) (y i) ≤ ((2*B : ℕ) : ℝ) *
        dist (send x, fun j : S i => x j) (send y, fun j : S i => y j) := by
    let Δ := dist (send x, fun j : S i => x j) (send y, fun j : S i => y j)
    have hstep (j : ℕ) (hΔ : Δ < (1/2 : ℝ)*ρ^(j+1)) : raw x j i = raw y j i := by
      have hPk : P x j = P y j := by
        funext k
        by_contra hn
        have hh := digit_disagreement_lower hρ hρ₁ hW
          (x := fun l => P x l k) (y := fun l => P y l k) hn
        have hdist : dist (send x k) (send y k) ≤ Δ := calc
          _ ≤ dist (send x) (send y) := dist_le_pi_dist _ _ _
          _ ≤ _ := by dsimp [Δ]; rw [Prod.dist_eq]; exact le_max_left _ _
        have hpow : ρ^(j+1) ≤ ρ^j :=
          pow_le_pow_of_le_one hρ.le hρ₁.le (Nat.le_succ j)
        exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans
          (hh.trans hdist))) hΔ
      have hfields := pack.injective hPk
      have hsendEq : f.send (raw x j) = f.send (raw y j) := congrArg Prod.fst hfields
      have hm : parity x j = parity y j := congrArg Prod.snd hfields
      have hs (w : S i) : raw x j w = raw y j w := by
        funext l
        have hdist : dist (x w l) (y w l) ≤ Δ := calc
          _ ≤ dist (x w) (y w) := dist_le_pi_dist _ _ _
          _ ≤ dist (fun t : S i => x t) (fun t : S i => y t) := dist_le_pi_dist _ _ _
          _ ≤ _ := by dsimp [Δ]; rw [Prod.dist_eq]; exact le_max_right _ _
        have hj : Δ < ρ^(j+1) := hΔ.trans_le
          (mul_le_of_le_one_left (pow_nonneg hρ.le _) (by norm_num))
        have hpre := prefix_parity_stable (NeZero.pos B) (hx w l) (hy w l)
          (hdist.trans_lt hj) (congrFun (congrFun hm w.val) l)
        exact Fin.ext (congrArg (fun t : ℕ => t % B) hpre)
      rw [← hf (raw x j) (fun _ _ => trivial) i, ← hf (raw y j) (fun _ _ => trivial) i]
      exact congrArg (f.decode i) (Prod.ext hsendEq (funext hs))
    change dist (x i) (y i) ≤ ((2*B : ℕ) : ℝ)*Δ
    apply (dist_pi_le_iff (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)).2
    intro k
    by_cases he : ∃ j, prefixIndex B j (x i k) ≠ prefixIndex B j (y i k)
    · have hne : Nat.find he ≠ 0 := by
        intro hz
        have hh := Nat.find_spec he
        rw [hz, prefixIndex_zero, prefixIndex_zero] at hh
        exact hh rfl
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hj' : prefixIndex B j (x i k) = prefixIndex B j (y i k) :=
        not_not.mp (Nat.find_min he (by omega))
      have hdist : (1/2 : ℝ)*ρ^(j+1) ≤ Δ := by
        apply le_of_not_gt
        intro hΔ
        have hsame := prefix_of_digit (hx i k) (hy i k) hj' (congrFun (hstep j hΔ) k)
        exact Nat.find_spec he (by simpa only [hj] using hsame)
      calc
        _ ≤ ρ^j := prefix_dist (NeZero.pos B) (hx i k) (hy i k) hj'
        _ = ((2*B : ℕ) : ℝ)*((1/2 : ℝ)*ρ^(j+1)) := by
          push_cast
          rw [pow_succ]
          dsimp [ρ]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)
    · have hzero : dist (x i k) (y i k) ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds
          (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁) fun j =>
            prefix_dist (NeZero.pos B) (hx i k) (hy i k)
              (not_not.mp (fun h => he ⟨j,h⟩))
      exact hzero.trans (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)
  obtain ⟨g, hsend, he, hg⟩ := index_extend_reached (S := S) send (2*B : ℕ) (by
    simpa only [NNReal.coe_natCast] using hgain)
  refine ⟨g, he, ?_, ?_, hg⟩
  · rw [hsend]
    apply Measurable.of_eval
    intro k
    apply measurable_of_tendsto_metrizable (f := fun j x =>
      ∑ l ∈ Finset.range j, (P x l k : ℝ)*ρ^l)
    · intro j
      apply Finset.measurable_sum
      intro l _
      apply Measurable.mul_const
      have hindex (i : Fin s) (u : Fin d) (z : ℕ) :
          Measurable (fun x : X => prefixIndex B z (x i u)) :=
        (measurable_prefixIndex B z).comp ((measurable_pi_apply u).comp (measurable_pi_apply i))
      have hr : Measurable (fun x => raw x l) :=
        Measurable.of_eval fun i => Measurable.of_eval fun u =>
          (measurable_of_countable (fun t : ℕ => (⟨t%B, Nat.mod_lt _ (NeZero.pos B)⟩ : Fin B))).comp
            (hindex i u (l+1))
      have hm : Measurable (fun x => parity x l) :=
        Measurable.of_eval fun i => Measurable.of_eval fun u =>
          (measurable_of_countable prefixParity).comp (hindex i u (l+1))
      exact (measurable_of_finite (fun z : Digits Q c × (Fin s → Digits 2 d) =>
        (pack z k : ℝ))).comp (((measurable_of_finite f.send).comp hr).prodMk hm)
    · apply tendsto_pi_nhds.mpr
      intro x
      exact (digit_summable hρ.le hρ₁ (fun l => P x l k)).hasSum.tendsto_sum_nat
  · unfold EncoderBound
    rw [hsend]
    intro x _ k
    have hzero : digitValue ρ (fun _ => (0 : Fin W)) = 0 := by simp [digitValue]
    have hh := digit_prefix_upper hρ.le hρ₁
      (x := fun l => P x l k) (y := fun _ => (0 : Fin W)) (j := 0)
      (fun l hl => (Nat.not_lt_zero l hl).elim)
    simpa [send, hzero, Real.dist_eq, ρ] using hh

#print axioms Network.decoder_only_digit_lift

def IndexDecoderRates (S : SideInfo s) : Set ℝ :=
  {r | ∃ (d b : ℕ) (_ : 0 < d) (f : IndexCode S d b ℝ ℝ) (R : ℝ) (L : NNReal),
    0 ≤ R ∧ IndexExact (Icc 0 1) f ∧ Measurable f.send ∧ EncoderBound f R ∧
      DecoderGains f L ∧ r = (b : ℝ)/d}

def IndexDecoderRegion (S : SideInfo s) : Set ℝ := closure (IndexDecoderRates S)

set_option maxHeartbeats 1200000 in
/-- Every finite binary zero-error index rate is a limit of fixed-base interval
    codes. The extra broadcast bits are precisely the raw-prefix parity budget. -/
theorem binary_rate_mem_decoder_region {c : ℕ} (hd : 0 < d)
    (f : IndexBinary S d c) (hf : IndexExact univ f) :
    (c : ℝ)/d ∈ IndexDecoderRegion S := by
  let k (j : ℕ) := j+1
  let m (j : ℕ) := k j+2
  let D (j : ℕ) := k j*d
  let C (j : ℕ) := m j*k j*c
  let b (j : ℕ) := m j*c+d*s
  let cost (j : ℕ) := (b j : ℝ) / D j
  have hcost (j : ℕ) : cost j ∈ IndexDecoderRates S := by
    let B := 2^m j
    let W := 2^k j
    have hW₀ : 0 < W := Nat.pow_pos (by norm_num)
    have hBW : B = 4*W := by dsimp [B,W,m]; rw [pow_add, mul_comm]; rfl
    have hB : 1 < B := by omega
    let : NeZero B := ⟨(Nat.zero_lt_of_lt hB).ne'⟩
    let : NeZero W := ⟨hW₀.ne'⟩
    obtain ⟨g,hg⟩ := index_parallel f hf (m j*k j)
    have hgroups : B^D j ≤ 2^((m j*k j)*d) := by simp [B,D,pow_mul,mul_assoc]
    obtain ⟨F,hF⟩ := index_recode (q' := 2) g hg hgroups (show 2^C j ≤ 2^C j from le_rfl)
    have hBreal : (1 : ℝ) < B := by exact_mod_cast hB
    have hρ : 0 < (B : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hBreal)
    have hρ₁ : (B : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hBreal
    have hsep : ((W : ℝ)/(1-((B : ℝ)⁻¹)))*((B : ℝ)⁻¹) ≤ 1/2 := by
      have hreal : (B : ℝ) = 4*(W : ℝ) := by exact_mod_cast hBW
      have hw : (W : ℝ)*(B : ℝ)⁻¹ = 1/4 := by
        rw [hreal, ← div_eq_mul_inv]
        field_simp
      have hsmall : (B : ℝ)⁻¹ ≤ 1/2 := by
        rw [← one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        simp only [one_mul]
        exact_mod_cast (show 2 ≤ B by omega)
      rw [div_mul_eq_mul_div, hw, div_le_iff₀ (sub_pos.mpr hρ₁)]
      linarith
    have hbudget : 2^C j * (2^D j)^s ≤ W^b j := by
      rw [← pow_mul, ← pow_add]
      dsimp [W]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by dsimp [b,C,D]; ring_nf; omega)
    obtain ⟨h, he, hm, hb, hl⟩ := decoder_only_digit_lift (b := b j) hB hsep F hF hbudget
    exact ⟨D j, b j, Nat.mul_pos (Nat.succ_pos j) hd, h, _, _, by positivity, he, hm, hb, hl, rfl⟩
  have hk : Tendsto (fun j : ℕ => (k j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto cost atTop (𝓝 ((c : ℝ)/d)) := by
    have hscale := hk.atTop_mul_const (show (0 : ℝ) < d by exact_mod_cast hd)
    have h := (hscale.const_div_atTop (2*(c : ℝ)+d*s)).const_add ((c : ℝ)/d)
    rw [add_zero] at h
    apply h.congr
    intro j
    have hkd : (k j : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    dsimp only [cost, b, D, m]
    push_cast
    field_simp [hkd, hd']; ring
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hcost)

/-- Manuscript 608, Theorem 1, exact clause, expressed as equality of the two
    closed finite-width cost sets, with Borel bounded sender and sup-Lipschitz receivers. -/
theorem decoder_only_interval_exact_region (S : SideInfo s) :
    IndexDecoderRegion S = IndexBinaryRegion S := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨d,b,hd,f,R,L,hR,hf,_,hb,hL,rfl⟩
    exact decoder_only_exact_converse hd f hf hR hb hL
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨d,b,hd,f,hf,rfl⟩
    exact binary_rate_mem_decoder_region hd f hf

#print axioms Network.decoder_only_interval_exact_region

end Network
