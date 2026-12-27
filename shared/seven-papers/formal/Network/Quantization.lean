import Network.Linearization
import Mathlib.Algebra.Order.Floor.Ring

namespace Network

open Set

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- At each gate, predecessors are consumed after quantization. The realized value
    at a gate is its local output just before any quantization for the next gates. -/
def quantizedInputs (f : Analog G d b)
    (q : ∀ v, Block (outputDim G d b v) → Block (outputDim G d b v)) :
    Analog G d b := fun v p => f v (p.1, fun w => q w (p.2 w))

set_option maxHeartbeats 600000 in
theorem quantized_propagation (f : Analog G d b)
    (q : ∀ v, Block (outputDim G d b v) → Block (outputDim G d b v))
    {L : Fin n → NNReal} (hL : Gains G L f)
    {M R η : ℝ} (hM : 1 ≤ M) (hLM : ∀ v, 2 * (L v : ℝ) ≤ M)
    (hR : 0 ≤ R) (hη : 0 ≤ η) {x y : Source d} (hxy : dist x y ≤ R)
    (hq : ∀ v z, dist (q v z) z ≤ η) (v : Fin n) :
    dist (run G (quantizedInputs G f q) x v) (run G f y v) ≤
      M ^ (v.val + 1) * (R + η) := by
  induction v using (measure (fun v : Fin n => v.val)).wf.induction with
  | h v ih =>
    let B := M ^ v.val * (R + η)
    have hB : R + η ≤ B := le_mul_of_one_le_left (add_nonneg hR hη) (one_le_pow₀ hM)
    have hB₀ : 0 ≤ B := (add_nonneg hR hη).trans hB
    have hraw : dist x y ≤ B + η := by linarith
    have hwire (w : G.incoming v) :
        dist (q w (run G (quantizedInputs G f q) x w)) (run G f y w) ≤ B + η := by
      have hw := G.earlier v w w.property
      have hpre := ih w hw
      have hpow : M ^ (w.val.val + 1) ≤ M ^ v.val :=
        pow_le_pow_right₀ hM (Nat.succ_le_of_lt hw)
      calc
        _ ≤ dist (q w (run G (quantizedInputs G f q) x w))
            (run G (quantizedInputs G f q) x w) +
            dist (run G (quantizedInputs G f q) x w) (run G f y w) := dist_triangle _ _ _
        _ ≤ η + B := add_le_add (hq _ _) (hpre.trans
          (mul_le_mul_of_nonneg_right hpow (add_nonneg hR hη)))
        _ = _ := add_comm _ _
    let z : Values d b G := fun w => q w (run G (quantizedInputs G f q) x w)
    let z' : Values d b G := run G f y
    let p := ports G v x z
    let p' := ports G v y z'
    have hp : dist p p' ≤ B + η :=
      ports_dist_le G (y := z) (y' := z') (v := v) (add_nonneg hB₀ hη) hraw hwire
    rw [run_ports G (quantizedInputs G f q) x v, run_ports G f y v]
    change dist (f v p) (f v p') ≤ _
    calc
      _ ≤ (L v : ℝ) * (B + η) :=
        ((hL v).dist_le_mul p p').trans (mul_le_mul_of_nonneg_left hp (L v).coe_nonneg)
      _ ≤ M * B := by
        have hηB : η ≤ B := by linarith
        calc
          _ ≤ (L v : ℝ) * (B + B) := mul_le_mul_of_nonneg_left
            (add_le_add_right hηB B) (L v).coe_nonneg
          _ = (2 * (L v : ℝ)) * B := by ring
          _ ≤ M * B := mul_le_mul_of_nonneg_right (hLM v) hB₀
      _ = _ := by dsimp [B]; rw [pow_succ]; ring

noncomputable def gridRound (c η z : ℝ) : ℝ := c + η * (⌊(z - c) / η⌋ : ℤ)

theorem gridRound_error (c z : ℝ) {η : ℝ} (hη : 0 < η) :
    dist (gridRound c η z) z ≤ η := by
  have hl := Int.floor_le ((z - c) / η)
  have hu := Int.lt_floor_add_one ((z - c) / η)
  have h₁ := (le_div_iff₀ hη).mp hl
  have h₂ := (div_lt_iff₀ hη).mp hu
  rw [Real.dist_eq, abs_le]
  unfold gridRound
  constructor <;> nlinarith

noncomputable def gridLabel (m : ℕ) (c η z : ℝ) : Fin (2 * m + 1) := by
  classical
  let j : ℤ := ⌊(z - c) / η⌋ + (m : ℤ)
  exact if h : 0 ≤ j ∧ j.toNat < 2 * m + 1 then ⟨j.toNat, h.2⟩ else 0

def gridValue {m : ℕ} (c η : ℝ) (j : Fin (2 * m + 1)) : ℝ :=
  c + η * ((j.val : ℝ) - m)

theorem gridLabel_value (m : ℕ) (c z : ℝ) {η : ℝ} (hη : 0 < η)
    (hz : dist z c ≤ η * m) : gridValue c η (gridLabel m c η z) = gridRound c η z := by
  rw [Real.dist_eq, abs_le] at hz
  have hl : ((-(m : ℤ) : ℤ) : ℝ) ≤ (z - c) / η := by
    apply (le_div_iff₀ hη).mpr
    push_cast
    linarith [hz.1]
  have hu : (z - c) / η < (((m : ℤ) + 1 : ℤ) : ℝ) := by
    apply (div_lt_iff₀ hη).mpr
    push_cast
    nlinarith [hz.2]
  have hl' := Int.le_floor.mpr hl
  have hu' := Int.floor_lt.mpr hu
  let j : ℤ := ⌊(z - c) / η⌋ + (m : ℤ)
  have hj : 0 ≤ j := by dsimp [j]; omega
  have hj' : j.toNat < 2 * m + 1 := by dsimp [j] at *; omega
  have hjcast : (↑j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
  unfold gridLabel
  rw [dite_eq_left (show 0 ≤ j ∧ j.toNat < 2 * m + 1 from ⟨hj, hj'⟩)]
  change c + η * ((j.toNat : ℝ) - m) = _
  rw [hjcast]
  dsimp [j, gridRound]
  push_cast
  ring

abbrev Digits (p k : ℕ) := Fin k → Fin p

def outputBase (p M : ℕ) (v : Fin n) : ℕ :=
  (G.demand v).elim M (fun _ => p)

abbrev Discrete (d : Fin s → ℕ) (b : Fin n → ℕ) (p M : ℕ) :=
  Diagram G (fun i => Digits p (d i))
    (fun v => Digits (outputBase G p M v) (outputDim G d b v))

def discreteWanted {p M : ℕ} {v : Fin n} {i : Fin s}
    (h : G.demand v = some i) (x : ∀ i, Digits p (d i)) :
    Digits (outputBase G p M v) (outputDim G d b v) :=
  fun k => Fin.cast (by simp [outputBase, h]) (x i (Fin.cast (by simp [outputDim, h]) k))

def ZeroError {p M : ℕ} (f : Discrete G d b p M) : Prop :=
  ∀ x v i (h : G.demand v = some i), run G f x v = discreteWanted G h x

noncomputable def closestLabel {p : ℕ} [NeZero p] (a : Fin p → ℝ) (r y : ℝ) : Fin p :=
  if h : ∃ i, dist y (a i) < r / 2 then Classical.choose h else 0

theorem closestLabel_correct {p : ℕ} [NeZero p] (a : Fin p → ℝ) {r y : ℝ}
    (hsep : ∀ i j, i ≠ j → r ≤ dist (a i) (a j)) (i : Fin p)
    (hi : dist y (a i) < r / 2) : closestLabel a r y = i := by
  classical
  unfold closestLabel
  rw [dite_eq_left (show ∃ j, dist y (a j) < r / 2 from ⟨i, hi⟩)]
  by_contra hne
  have hc := Classical.choose_spec (show ∃ j, dist y (a j) < r / 2 from ⟨i, hi⟩)
  have hl := hsep _ _ hne
  have htri := dist_triangle (a (Classical.choose (show ∃ j, dist y (a j) < r / 2 from ⟨i, hi⟩)))
    y (a i)
  rw [dist_comm _ y] at htri
  linarith

noncomputable def labelOutput {p : ℕ} (m : ℕ) (c : Values d b G) (η : ℝ)
    (decode : ℝ → Fin p) (v : Fin n) (z : Block (outputDim G d b v)) :
    Digits (outputBase G p (2*m+1) v) (outputDim G d b v) :=
  fun k => if h : G.demand v = none then
    Fin.cast (by simp [outputBase, h]) (gridLabel m (c v k) η (z k))
  else
    Fin.cast (by cases hv : G.demand v <;> simp_all [outputBase]) (decode (z k))

def readWire {p m : ℕ} (c : Values d b G) (η : ℝ) {v : Fin n}
    (h : G.demand v = none) (z : Digits (outputBase G p (2*m+1) v) (outputDim G d b v)) :
    Block (outputDim G d b v) :=
  fun k => gridValue (m := m) (c v k) η (Fin.cast (by simp [outputBase, h]) (z k))

theorem readWire_labelOutput {p : ℕ} (m : ℕ) (c : Values d b G) {η : ℝ} (hη : 0 < η)
    (decode : ℝ → Fin p) {v : Fin n} (hv : G.demand v = none) (z : Block (outputDim G d b v))
    (hb : dist z (c v) ≤ η * m) :
    readWire G c η hv (labelOutput G m c η decode v z) =
      fun k => gridRound (c v k) η (z k) := by
  funext k
  simp only [readWire, labelOutput, dite_eq_left hv, Fin.cast_cast, Fin.cast_eq_self]
  exact gridLabel_value m (c v k) (z k) hη ((dist_le_pi_dist z (c v) k).trans hb)

set_option maxHeartbeats 800000 in
/-- Quantize actual wires of an exact analog DAG on a separated finite source alphabet.
    Each source has `p ^ d i` choices and each wire has `(2*m+1) ^ b v` choices. -/
theorem analog_to_discrete {K : Set ℝ} (f : Analog G d b) (hf : Exact G K f)
    {L : Fin n → NNReal} (hL : Gains G L f) {p : ℕ} [NeZero p] (a : Fin p → ℝ)
    {r R center M : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (a i) (a j))
    (ha : ∀ i, a i ∈ K) (haR : ∀ i, dist (a i) center ≤ R)
    (hM : 1 ≤ M) (hLM : ∀ v, 2 * (L v : ℝ) ≤ M) :
    let η := r / (4 * M ^ n)
    let m := ⌈M ^ n * (R + η) / η⌉₊
    ∃ F : Discrete G d b p (2*m+1), ZeroError G F := by
  dsimp only
  let η := r / (4 * M ^ n)
  let m := ⌈M ^ n * (R + η) / η⌉₊
  change ∃ F : Discrete G d b p (2*m+1), ZeroError G F
  have hMn : 0 < M ^ n := pow_pos (by linarith) _
  have hη : 0 < η := by dsimp [η]; positivity
  let base : Source d := fun _ _ => center
  let c : Values d b G := run G f base
  let q (v : Fin n) (z : Block (outputDim G d b v)) : Block (outputDim G d b v) :=
    fun k => gridRound (c v k) η (z k)
  let fq := quantizedInputs G f q
  have hq (v : Fin n) (z : Block (outputDim G d b v)) : dist (q v z) z ≤ η :=
    (dist_pi_le_iff hη.le).2 fun k => gridRound_error (c v k) (z k) hη
  let decode := closestLabel a r
  let labels := labelOutput G m c η decode
  let F : Discrete G d b p (2*m+1) := fun v inputs =>
    labels v (f v (fun i k => a (inputs.1 i k), fun w =>
      readWire G c η (G.incomingWire v w w.property) (inputs.2 w)))
  refine ⟨F, fun x v i hv => ?_⟩
  let raw : Source d := fun i k => a (x i k)
  have hraw : dist raw base ≤ R :=
    (dist_pi_le_iff hR).2 fun i => (dist_pi_le_iff hR).2 fun k => haR (x i k)
  have hpow (w : Fin n) : M ^ (w.val + 1) ≤ M ^ n :=
    pow_le_pow_right₀ hM (Nat.succ_le_of_lt w.isLt)
  have hbound (w : Fin n) : dist (run G fq raw w) (c w) ≤ η * m := calc
    _ ≤ M ^ (w.val + 1) * (R + η) :=
      quantized_propagation G f q hL hM hLM hR hη.le hraw hq w
    _ ≤ M ^ n * (R + η) := mul_le_mul_of_nonneg_right (hpow w) (add_nonneg hR hη.le)
    _ ≤ _ := by
      rw [mul_comm η]
      exact (div_le_iff₀ hη).mp (Nat.le_ceil _)
  have hrun (w : Fin n) : run G F x w = labels w (run G fq raw w) := by
    apply run_unique
    intro u
    rw [run_ports G fq raw u]
    change labels u (f u (fun j => raw j, fun j : G.incoming u => q j (run G fq raw j))) =
      labels u (f u (fun j => raw j, fun j : G.incoming u =>
        readWire G c η (G.incomingWire u j j.property) (labels j (run G fq raw j))))
    congr 2
    apply Prod.ext
    · rfl
    · funext j
      exact (readWire_labelOutput G m c hη decode (G.incomingWire u j j.property)
        (run G fq raw j) (hbound j)).symm
  have herr : dist (run G fq raw v) (wanted G hv raw) < r / 2 := by
    rw [← hf raw (fun i k => ha (x i k)) v i hv]
    have h := quantized_propagation G f q hL hM hLM (R := 0) le_rfl hη.le
      (x := raw) (y := raw) (by simp) hq v
    rw [zero_add] at h
    refine h.trans_lt ((mul_le_mul_of_nonneg_right (hpow v) hη.le).trans_lt ?_)
    dsimp [η]
    rw [show M ^ n * (r / (4 * M ^ n)) = r / 4 by field_simp]
    linarith
  rw [hrun]
  funext k
  apply Fin.ext
  have hlabel : dist (run G fq raw v k) (a (x i (Fin.cast (by simp [outputDim, hv]) k))) <
      r / 2 := (dist_le_pi_dist (run G fq raw v) (wanted G hv raw) k).trans_lt herr
  simp only [labels, labelOutput, dite_eq_right (by simp [hv] : G.demand v ≠ none),
    discreteWanted, Fin.val_cast]
  exact congrArg Fin.val (closestLabel_correct a hsep _ hlabel)

#print axioms Network.quantized_propagation
#print axioms Network.analog_to_discrete

end Network
