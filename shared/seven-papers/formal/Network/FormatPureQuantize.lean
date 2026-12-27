import Network.Quantization

namespace Network

open Set

variable {s n : ℕ} {G : Topology s n} {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- A pure source gate has one raw group and no incoming wires. All
    subsequent gates obtain their inputs exclusively from wires. -/
structure FormatPureSources (G : Topology s n) where
  source : Fin n → Prop
  root : ∀ v, source v → G.incoming v = ∅
  localRaw : ∀ v, source v → (G.raw v).card = 1
  wire : ∀ v, source v → G.demand v = none
  noRaw : ∀ v, ¬ source v → G.raw v = ∅

/-- A topological error estimate starting with the actual local source
    outputs. Borel source gates may be discontinuous. The estimate at all
    other gates uses only the distances of their actual parent wires. -/
theorem format_pure_propagation (P : FormatPureSources G) (f : Analog G d b)
    (q : ∀ v, Block (outputDim G d b v) → Block (outputDim G d b v))
    {L : Fin n → NNReal} (hL : ∀ v, ¬ P.source v → LipschitzWith (L v) (f v))
    {M E η : ℝ} (hM : 1 ≤ M) (hLM : ∀ v, 2*(L v:ℝ) ≤ M)
    (hE : 0 ≤ E) (hη : 0 ≤ η) {x y : Source d}
    (hs : ∀ v, P.source v → dist (run G f x v) (run G f y v) ≤ E)
    (hq : ∀ v z, dist (q v z) z ≤ η) (v : Fin n) :
    dist (run G (quantizedInputs G f q) x v) (run G f y v) ≤ M^(v.val+1)*(E+η) := by
  classical
  let fq := quantizedInputs G f q
  change dist (run G fq x v) (run G f y v) ≤ _
  induction v using (measure (fun v : Fin n => v.val)).wf.induction with
  | h v ih =>
    have hyp : 0 ≤ E+η := add_nonneg hE hη
    by_cases hv : P.source v
    · have h : run G fq x v = run G f x v := by
        rw [run_ports G fq, run_ports G f]
        apply congrArg (f v)
        apply Prod.ext
        · rfl
        · funext w
          exact (Finset.notMem_empty w.val (P.root v hv ▸ w.property)).elim
      rw [h]
      exact (hs v hv).trans ((le_add_of_nonneg_right hη).trans
        (le_mul_of_one_le_left hyp (one_le_pow₀ hM)))
    · let B := M^v.val*(E+η)
      have hB : E+η ≤ B := le_mul_of_one_le_left hyp (one_le_pow₀ hM)
      have hB₀ : 0 ≤ B := hyp.trans hB
      have hw (w : G.incoming v) :
          dist (q w (run G fq x w)) (run G f y w) ≤ B+η := by
        have hs' := ih w (G.earlier v w w.property)
        have hpow : M^(w.val.val+1) ≤ M^v.val :=
          pow_le_pow_right₀ hM (Nat.succ_le_of_lt (G.earlier v w w.property))
        exact (dist_triangle _ (run G fq x w) _).trans ((add_le_add (hq _ _)
          (hs'.trans (mul_le_mul_of_nonneg_right hpow hyp))).trans_eq (add_comm _ _))
      let z : Values d b G := fun w => q w (run G fq x w)
      have hp : dist (ports G v x z) (ports G v y (run G f y)) ≤ B+η := by
        rw [Prod.dist_eq, max_le_iff]
        refine ⟨(dist_pi_le_iff (add_nonneg hB₀ hη)).2 ?_,
          (dist_pi_le_iff (add_nonneg hB₀ hη)).2 hw⟩
        intro i
        exact (Finset.notMem_empty i.val (P.noRaw v hv ▸ i.property)).elim
      rw [run_ports G fq, run_ports G f]
      change dist (f v (ports G v x z)) (f v (ports G v y (run G f y))) ≤ _
      calc
        _ ≤ (L v:ℝ)*(B+η) := (hL v hv).dist_le_mul _ _ |>.trans
          (mul_le_mul_of_nonneg_left hp (L v).coe_nonneg)
        _ ≤ (L v:ℝ)*(B+B) := mul_le_mul_of_nonneg_left
          (add_le_add_right ((le_add_of_nonneg_left hE).trans hB) _) (L v).coe_nonneg
        _ = (2*(L v:ℝ))*B := by ring
        _ ≤ M*B := mul_le_mul_of_nonneg_right (hLM _) hB₀
        _ = _ := by dsimp [B]; rw [pow_succ]; ring

/-- Finite label execution on the original DAG. Each wire uses one
    `Fin (2*m+1)` label per real coordinate. Successful inputs need only
    an analog terminal error strictly below half the source separation
    after the propagated quantization error is added. -/
theorem format_pure_finite_resolution (P : FormatPureSources G) (f : Analog G d b)
    {L : Fin n → NNReal} (hL : ∀ v, ¬ P.source v → LipschitzWith (L v) (f v))
    {M E η r : ℝ} (hM : 1 ≤ M) (hLM : ∀ v, 2*(L v:ℝ) ≤ M)
    (hE : 0 ≤ E) (hη : 0 < η) {p : ℕ} [NeZero p] (a : Fin p → ℝ)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (a i) (a j))
    (base : Source d)
    (hs : ∀ x : ∀ i, Digits p (d i), ∀ v, P.source v →
      dist (run G f (fun i k => a (x i k)) v) (run G f base v) ≤ E) :
    let m := ⌈M^n*(E+η)/η⌉₊
    ∃ F : Discrete G d b p (2*m+1), ∀ x : ∀ i, Digits p (d i), ∀ v i
      (hv : G.demand v = some i),
      dist (run G f (fun i k => a (x i k)) v) (wanted G hv (fun i k => a (x i k))) +
        M^n*η < r/2 → run G F x v = discreteWanted G hv x := by
  let m := ⌈M^n*(E+η)/η⌉₊
  let c : Values d b G := run G f base
  let q (v : Fin n) (z : Block (outputDim G d b v)) := fun k => gridRound (c v k) η (z k)
  let fq := quantizedInputs G f q
  have hq (v : Fin n) (z : Block (outputDim G d b v)) : dist (q v z) z ≤ η :=
    (dist_pi_le_iff hη.le).2 fun k => gridRound_error (c v k) (z k) hη
  let decode := closestLabel a r
  let labels := labelOutput G m c η decode
  let F : Discrete G d b p (2*m+1) := fun v inputs =>
    labels v (f v (fun i k => a (inputs.1 i k), fun w =>
      readWire G c η (G.incomingWire v w w.property) (inputs.2 w)))
  refine ⟨F, fun x v i hv hvE => ?_⟩
  let raw : Source d := fun i k => a (x i k)
  have hpow (w : Fin n) : M^(w.val+1) ≤ M^n := pow_le_pow_right₀ hM (Nat.succ_le_of_lt w.isLt)
  have hbound (w : Fin n) : dist (run G fq raw w) (c w) ≤ η*m := calc
    _ ≤ M^(w.val+1)*(E+η) := format_pure_propagation P f q hL hM hLM hE hη.le (hs x) hq w
    _ ≤ M^n*(E+η) := mul_le_mul_of_nonneg_right (hpow w) (add_nonneg hE hη.le)
    _ ≤ _ := by rw [mul_comm η]; exact (div_le_iff₀ hη).mp (Nat.le_ceil _)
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
  have herror : dist (run G fq raw v) (run G f raw v) ≤ M^n*η := by
    have h := format_pure_propagation P f q hL hM hLM (E := 0) le_rfl hη.le
      (x := raw) (y := raw) (fun _ _ => by simp) hq v
    rw [zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hpow v) hη.le)
  have herr : dist (run G fq raw v) (wanted G hv raw) < r/2 :=
    (dist_triangle _ (run G f raw v) _).trans_lt ((add_le_add_left herror _).trans_lt
      ((add_comm _ _).le.trans_lt hvE))
  rw [hrun]
  funext k
  apply Fin.ext
  have hlabel : dist (run G fq raw v k) (a (x i (Fin.cast (by simp [outputDim, hv]) k))) < r/2 :=
    (dist_le_pi_dist (run G fq raw v) (wanted G hv raw) k).trans_lt herr
  simp only [labels, labelOutput, dite_eq_right (by simp [hv] : G.demand v ≠ none),
    discreteWanted, Fin.val_cast]
  exact congrArg Fin.val (closestLabel_correct a hsep _ hlabel)

#print axioms Network.format_pure_propagation
#print axioms Network.format_pure_finite_resolution

end Network
