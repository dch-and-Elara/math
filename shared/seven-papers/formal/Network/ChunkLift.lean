import Network.BoundedExtension

namespace Network

open MeasureTheory

variable {s n : ℕ} {a d : Fin s → ℕ} {b c : Fin n → ℕ} {G : Topology s n}
    {f : Discrete G d b 2 2} {μ : Measure ℝ} {K : Set ℝ} {T : SeparatedPartitions K}
    {m M : ℕ} {ε R : ℝ}

noncomputable def streamGain (T : SeparatedPartitions K) (m M : ℕ) (R : ℝ) : NNReal :=
  Real.toNNReal ((max (max (2*R) (T.diameter / T.lambda^m)) (M / (1 - T.lambda^m))) /
    min T.separation (1 / 2))

set_option maxHeartbeats 2400000 in
/-- Lift the accepted prefix of an imperfect binary scheme. A terminal only
    needs the final cell witness on accepted inputs. Simultaneous acceptance
    ensures that shorter prefixes agree, hence interpolation costs a gain
    independent of the horizon, the spatial dimensions and the table sizes. -/
theorem lift_schedule (S : ChunkSchedule G f T μ a m ε) (J : ℕ)
    (hR : 0 ≤ R) (hK : ∀ x ∈ K, |x| ≤ R)
    (hρ₁ : T.lambda^m < 1) (hM : (M / (1 - T.lambda^m) : ℝ) * T.lambda^m ≤ 1/2)
    (hw : ∀ v, G.demand v = none → 2^b v ≤ M^c v) :
    ∃ F : Analog G a c, Gains G (fun _ => streamGain T m M R) F ∧
      (∀ x, S.Good J x → ∀ v : DemandGate G, ∀ k,
        dist (run G F x v k) (wanted G (demandGroup_spec G v) x k) ≤
          T.diameter * (T.lambda^m)^J) ∧
      ∀ x, ∀ v : DemandGate G, ∀ k, |run G F x v k| ≤ R := by
  classical
  let ρ := T.lambda^m
  have hρ : 0 < ρ := pow_pos T.lambda_pos _
  have he (v : Fin n) (hv : G.demand v = none) :
      Nonempty (DiscreteValue G d b 2 2 v ↪ Digits M (outputDim G a c v)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_congr (wireLabels G hv), digits_card, digits_card]
    simpa [outputDim,hv] using hw v hv
  let E (v : Fin n) (hv : G.demand v = none) := (he v hv).some
  let W (x : Source a) (j : ℕ) := run G f (S.messages x j)
  let digit (x : Source a) (v : Fin n) (hv : G.demand v = none)
      (k : Fin (outputDim G a c v)) : Stream M := fun j => E v hv (W x j v) k
  let rep (x : Source a) : Source a := fun i k =>
    cellWitness T (J*m) (T.label (J*m) (x i k))
  let Y (x : Source a) : Values a c G := fun v =>
    if hv : G.demand v = none then fun k => digitValue ρ (digit x v hv k)
    else wanted G (Classical.choose_spec (Option.ne_none_iff_exists'.mp hv)) (rep x)
  have yt (x : Source a) {v : Fin n} {i : Fin s} (hv : G.demand v = some i) :
      Y x v = wanted G hv (rep x) := by
    dsimp only [Y]
    rw [dite_eq_right (by simp [hv] : G.demand v ≠ none)]
    exact wanted_unique G _ hv _
  have hb (x : Source a) (hx : S.Good J x) (v : DemandGate G) (k : Fin (outputDim G a c v)) :
      |Y x v k| ≤ R := by
    rw [yt x (demandGroup_spec G v)]
    exact hK _ (cellWitness_spec T (hx.1 _ _) _).1
  let C := max (max (2*R) (T.diameter / ρ)) ((M : ℝ) / (1-ρ))
  let u := min T.separation (1/2)
  have hu : 0 < u := lt_min T.separation_pos (by norm_num)
  have h2 : 2*R ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hdia : T.diameter / ρ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 0 ≤ C := (by positivity : 0 ≤ 2*R).trans h2
  have hport (v : Fin n) (x y : Source a) (hx : S.Good J x) (hy : S.Good J y) :
      dist (Y x v) (Y y v) ≤ (streamGain T m M R : ℝ) *
        dist (ports G v x (Y x)) (ports G v y (Y y)) := by
    let D (z : Source a) (j : ℕ) := ports G v (S.messages z j) (W z j)
    let Δ := dist (ports G v x (Y x)) (ports G v y (Y y))
    change dist (Y x v) (Y y v) ≤ (Real.toNNReal (C/u) : ℝ) * Δ
    rw [Real.coe_toNNReal _ (div_nonneg hC hu.le)]
    apply prefix_lipschitz hρ hρ₁ hu hC dist_nonneg (D x) (D y)
    · intro j hj
      have hh (l : ℕ) (hl : l < j) : W x l v = W y l v := by
        change run G f (S.messages x l) v = run G f (S.messages y l) v
        rw [run_ports,run_ports]
        exact congrArg (f v) (hj l hl)
      apply (dist_pi_le_iff (mul_nonneg hC (pow_nonneg hρ.le _))).mpr
      intro k
      by_cases hv : G.demand v = none
      · have hp : SamePrefix (digit x v hv k) (digit y v hv k) j :=
          fun l hl => congrArg (fun z => E v hv z k) (hh l hl)
        simp only [Y, dite_eq_left hv]
        exact (digit_prefix_upper hρ.le hρ₁ hp).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.le _))
      obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hv
      rw [yt x hi,yt y hi]
      let k' := Fin.cast (m := a i) (by simp [outputDim,hi]) k
      change dist (rep x i k') (rep y i k') ≤ _
      have hxr := (cellWitness_spec T (hx.1 i k') (J*m)).1
      have hyr := (cellWitness_spec T (hy.1 i k') (J*m)).1
      cases j with
      | zero =>
        rw [pow_zero, mul_one, Real.dist_eq]
        exact (abs_sub _ _).trans ((add_le_add (hK _ hxr) (hK _ hyr)).trans
          (by rw [← two_mul]; exact h2))
      | succ j =>
        by_cases hjJ : j ≤ J
        · have hrec := S.recover hx hy hi hjJ (fun l hl => hh l (by omega))
          have hle := Nat.mul_le_mul_right m hjJ
          have heq : T.label (j*m) (rep x i k') = T.label (j*m) (rep y i k') :=
            (cellWitness_prefix T (hx.1 i k') hle).trans
              ((congrFun hrec k').trans (cellWitness_prefix T (hy.1 i k') hle).symm)
          calc
            _ ≤ T.diameter * T.lambda^(j*m) := T.diam_bound _ _ _ hxr hyr heq
            _ = (T.diameter/ρ)*ρ^(j+1) := by
              rw [Nat.mul_comm j, pow_mul, pow_succ]
              change T.diameter * ρ^j = _
              field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right hdia (pow_nonneg hρ.le _)
        · have hrec := S.recover hx hy hi le_rfl (fun l hl => hh l (by omega))
          have heq : rep x i k' = rep y i k' := congrArg (cellWitness T _) (congrFun hrec k')
          rw [heq,dist_self]
          exact mul_nonneg hC (pow_nonneg hρ.le _)
    · intro j hΔ
      apply Prod.ext
      · funext i
        apply congrArg (S.enc j i)
        funext k
        by_contra hne
        have hsmall : dist (x i k) (y i k) ≤ Δ :=
          (dist_le_pi_dist _ _ k).trans ((dist_le_pi_dist (ports G v x (Y x)).1
            (ports G v y (Y y)).1 i).trans (by dsimp [Δ]; rw [Prod.dist_eq]; exact le_max_left _ _))
        have hbig := T.gap_bound (j*m) _ _ (hx.1 i k) (hy.1 i k) hne
        rw [Nat.mul_comm j, pow_mul] at hbig
        exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (min_le_left _ _)
          (pow_nonneg hρ.le _)).trans (hbig.trans hsmall))) hΔ
      · funext w
        have hv := G.incomingWire v w w.property
        apply (E w hv).injective
        funext k
        by_contra hne
        have hsmall : dist (Y x w k) (Y y w k) ≤ Δ :=
          (dist_le_pi_dist _ _ k).trans ((dist_le_pi_dist (ports G v x (Y x)).2
            (ports G v y (Y y)).2 w).trans (by dsimp [Δ]; rw [Prod.dist_eq]; exact le_max_right _ _))
        have hbig := digit_disagreement_lower hρ hρ₁ hM
          (x := digit x w hv k) (y := digit y w hv k) (j := j) hne
        dsimp only [Y] at hsmall
        rw [dite_eq_left hv, dite_eq_left hv] at hsmall
        exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (min_le_right _ _)
          (pow_nonneg hρ.le _)).trans (hbig.trans hsmall))) hΔ
  obtain ⟨F,hF,hrun,hclip⟩ :=
    realize_bounded_on G (S.Good J) Y (streamGain T m M R) hR hb hport
  refine ⟨F,hF,fun x hx v k => ?_,hclip⟩
  rw [hrun x hx, yt x (demandGroup_spec G v), ← pow_mul, Nat.mul_comm m]
  exact T.diam_bound (J*m) _ _ (cellWitness_spec T (hx.1 _ _) (J*m)).1
    (hx.1 _ _) (cellWitness_spec T (hx.1 _ _) (J*m)).2

#print axioms Network.lift_schedule

end Network
