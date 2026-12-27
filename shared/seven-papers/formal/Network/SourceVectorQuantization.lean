import Network.SourceVectorModel

namespace Network.VectorSource
open Set
variable {aDim s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

noncomputable def closestLabel {p : ℕ} [NeZero p] (a : Fin p → Block aDim) (r : ℝ) (y : Block aDim) : Fin p :=
  if h : ∃ i, dist y (a i) < r / 2 then Classical.choose h else 0

theorem closestLabel_correct {p : ℕ} [NeZero p] (a : Fin p → Block aDim) {r : ℝ} {y : Block aDim}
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

def terminalSlot {v : Fin n} (h : G.demand v ≠ none)
    (k : Fin (outputDim G d b v)) (j : Fin aDim) :
    Fin (outputDim G (wide aDim d) b v) :=
  Fin.cast (by cases hv : G.demand v <;> simp_all [outputDim,wide]) (finProdFinEquiv (k,j))

noncomputable def labelOutput {p : ℕ} (m : ℕ) (c : Values (wide aDim d) b G) (η : ℝ)
    (decode : Block aDim → Fin p) (v : Fin n) (z : Block (outputDim G (wide aDim d) b v)) :
    Digits (outputBase G p (2*m+1) v) (outputDim G d b v) :=
  fun k => if h : G.demand v = none then
    let j := Fin.cast (m := outputDim G (wide aDim d) b v) (by simp [outputDim,h]) k
    Fin.cast (by simp [outputBase,h]) (gridLabel m (c v j) η (z j))
  else
    Fin.cast (by cases hv : G.demand v <;> simp_all [outputBase])
      (decode fun j => z (terminalSlot G h k j))

def readWire {p m : ℕ} (c : Values (wide aDim d) b G) (η : ℝ) {v : Fin n}
    (h : G.demand v = none) (z : Digits (outputBase G p (2*m+1) v) (outputDim G d b v)) :
    Block (outputDim G (wide aDim d) b v) :=
  fun k => gridValue (m := m) (c v k) η (Fin.cast (by simp [outputBase, h])
    (z (Fin.cast (by simp [outputDim,h]) k)))

theorem readWire_labelOutput {p : ℕ} (m : ℕ) (c : Values (wide aDim d) b G) {η : ℝ} (hη : 0 < η)
    (decode : Block aDim → Fin p) {v : Fin n} (hv : G.demand v = none)
    (z : Block (outputDim G (wide aDim d) b v))
    (hb : dist z (c v) ≤ η * m) :
    readWire G c η hv (labelOutput G m c η decode v z) =
      fun k => gridRound (c v k) η (z k) := by
  funext k
  simp only [readWire, labelOutput, dite_eq_left hv, Fin.cast_cast, Fin.cast_eq_self]
  exact gridLabel_value m (c v k) (z k) hη ((dist_le_pi_dist z (c v) k).trans hb)

def expand {p k : ℕ} (a : Fin p → Block aDim) (z : Digits p k) : Block (k*aDim) :=
  fun j => a (z (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2

theorem expand_symbol {p k : ℕ} (a : Fin p → Block aDim) (z : Digits p k) (j : Fin k) :
    symbol (expand a z) j = a (z j) := by
  ext
  simp [symbol,expand]

set_option maxHeartbeats 800000 in
/-- Quantize actual wires of an exact analog DAG on a separated finite source alphabet.
    Each source has `p ^ d i` choices and each wire has `(2*m+1) ^ b v` choices. -/
theorem analog_to_discrete {K : Set (Block aDim)} (f : Analog G (wide aDim d) b) (hf : Exact G K f)
    {L : Fin n → NNReal} (hL : Gains G L f) {p : ℕ} [NeZero p] (a : Fin p → Block aDim)
    {r R M : ℝ} {center : Block aDim} (hr : 0 < r) (hR : 0 ≤ R)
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
  let base : Source (wide aDim d) := fun _ j => center (finProdFinEquiv.symm j).2
  let c : Values (wide aDim d) b G := run G f base
  let q (v : Fin n) (z : Block (outputDim G (wide aDim d) b v)) : Block (outputDim G (wide aDim d) b v) :=
    fun k => gridRound (c v k) η (z k)
  let fq := quantizedInputs G f q
  have hq (v : Fin n) (z : Block (outputDim G (wide aDim d) b v)) : dist (q v z) z ≤ η :=
    (dist_pi_le_iff hη.le).2 fun k => gridRound_error (c v k) (z k) hη
  let decode := closestLabel a r
  let labels := labelOutput G m c η decode
  let F : Discrete G d b p (2*m+1) := fun v inputs =>
    labels v (f v (fun i => expand a (inputs.1 i), fun w =>
      readWire G c η (G.incomingWire v w w.property) (inputs.2 w)))
  refine ⟨F, fun x v i hv => ?_⟩
  let raw : Source (wide aDim d) := fun i => expand a (x i)
  have hraw : dist raw base ≤ R :=
    (dist_pi_le_iff hR).2 fun i => (dist_pi_le_iff hR).2 fun k =>
      (dist_le_pi_dist _ _ (finProdFinEquiv.symm k).2).trans (haR (x i (finProdFinEquiv.symm k).1))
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
    have hh : Supported (d := d) K raw := by
      intro i k
      unfold raw
      rw [expand_symbol]
      exact ha _
    rw [← hf raw hh v i hv]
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
  have hne : G.demand v ≠ none := by simp [hv]
  let u := Fin.cast (m := d i) (by simp [outputDim,hv]) k
  let T := terminalSlot (aDim := aDim) (b := b) (d := d) G hne k
  have hterm (j : Fin aDim) : wanted G (b := b) hv raw (T j) = a (x i u) j := by
    have he : Fin.cast (m := wide aDim d i) (by simp [outputDim,hv]) (T j) =
        finProdFinEquiv (u,j) := by
      apply Fin.ext
      change j.val + aDim*k.val = j.val + aDim*u.val
      rfl
    unfold wanted
    rw [he]
    simp [raw,expand]
  have hlabel : dist (fun j => run G fq raw v (T j)) (a (x i u)) < r / 2 := by
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr ?_) herr
    intro j
    rw [← hterm j]
    exact dist_le_pi_dist _ _ _
  simp only [labels, labelOutput, dite_eq_right hne,discreteWanted,Fin.val_cast]
  exact congrArg Fin.val (closestLabel_correct a hsep _ hlabel)

#print axioms Network.VectorSource.analog_to_discrete
end Network.VectorSource
