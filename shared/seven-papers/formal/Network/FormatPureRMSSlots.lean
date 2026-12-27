import Network.FormatPureRMS
import Network.FormatPackets
import Network.FormatTruncation

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal

variable {s n : ℕ} {G : Topology s n} {d a : Fin s → ℕ} {b c : Fin n → ℕ}

/-- Each level is a complete discrete DAG execution. Source gates compute
    their streams from their own raw group alone. Downstream port distances
    reveal complete slot inputs, and the terminal prefix may lag by `D`. -/
theorem format_pure_common_slots (P : FormatPureSources G) {B M : ℕ} [NeZero B]
    (hB : 1 < B) (hsep : ((M:ℝ)/(1-(B:ℝ)⁻¹))*(B:ℝ)⁻¹ ≤ 1/2)
    (base : Discrete G d b 2 2) (hw : ∀ v, G.demand v = none → 2^b v ≤ M^c v)
    (enc : ∀ i, Block (a i) → ℕ → Digits 2 (d i))
    (hm : ∀ i j, Measurable (fun x => enc i x j))
    (J D : ℕ) (Good : Set (Source a)) (hsupp : ∀ x ∈ Good, Supported (Icc 0 1) x)
    (hprefix : ∀ (v : DemandGate G) x y, x ∈ Good → y ∈ Good → ∀ k ≤ J,
      (∀ l < k+D, run G base (fun i => enc i (x i) l) v = run G base (fun i => enc i (y i) l) v) →
      wordLabel (formatPrefix B k) (x (demandGroup G v)) =
        wordLabel (formatPrefix B k) (y (demandGroup G v))) :
    let ρ := (B:ℝ)⁻¹
    let C := max (ρ^D)⁻¹ ((M:ℝ)/(1-ρ))
    ∃ f : Analog G a c, FormatPureAdmissible P (M/(1-ρ)) (fun _ => Real.toNNReal (2*C)) f ∧
      (∀ x ∈ Good, ∀ v : DemandGate G, ∀ k,
        dist (run G f x v k) (wanted G (demandGroup_spec G v) x k) ≤ ρ^J) ∧
      ∀ x, ∀ v : DemandGate G, ∀ k, run G f x v k ∈ Icc (0:ℝ) 1 := by
  classical
  let ρ := (B:ℝ)⁻¹
  have hB' : 1 < (B:ℝ) := by exact_mod_cast hB
  have hρ : 0 < ρ := inv_pos.mpr (zero_lt_one.trans hB')
  have hρ₁ : ρ < 1 := inv_lt_one_of_one_lt₀ hB'
  let R := (M:ℝ)/(1-ρ)
  let C := max (ρ^D)⁻¹ R
  have hC : 0 ≤ C := (by positivity : 0 ≤ (ρ^D)⁻¹).trans (le_max_left _ _)
  let L := Real.toNNReal (2*C)
  have hE (v : Fin n) (h : G.demand v = none) :
      Nonempty (DiscreteValue G d b 2 2 v ↪ Digits M (outputDim G a c v)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_congr (wireLabels G h),digits_card,digits_card]
    simpa only [outputDim,h,Option.elim_none] using hw v h
  let E (v : Fin n) (h : G.demand v = none) := (hE v h).some
  let A (x : Source a) (j : ℕ) := fun i => enc i (x i) j
  let W (x : Source a) (j : ℕ) := run G base (A x j)
  let tag (x : Source a) (v : Fin n) (h : G.demand v = none) (k : Fin (outputDim G a c v)) :=
    fun j => E v h (W x j v) k
  let rep (x : Source a) : Source a := fun i k => formatPrefixRepresentative B J (x i k)
  let Y (x : Source a) : Values a c G := fun v =>
    if h : G.demand v = none then fun k => digitValue ρ (tag x v h k)
    else wanted G (Classical.choose_spec (Option.ne_none_iff_exists'.mp h)) (rep x)
  have Yt (x : Source a) {v : Fin n} {i : Fin s} (hv : G.demand v = some i) :
      Y x v = wanted G hv (rep x) := by
    dsimp only [Y]
    rw [dite_eq_right (by simp [hv] : G.demand v ≠ none)]
    exact wanted_unique G _ hv _
  let grd (v : Fin n) (h : P.source v) (z : Inputs G (fun i => Block (a i))
      (fun w => Block (outputDim G a c w)) v) (k : Fin (outputDim G a c v)) (j : ℕ) :=
    E v (P.wire v h) (base v (fun i => enc i (z.1 i) j, fun w =>
      (Finset.notMem_empty w.val (P.root v h ▸ w.property)).elim)) k
  let F : Analog G a c := fun v z => if h : P.source v then
    fun k => digitValue ρ (grd v h z k) else 0
  have hF (v : Fin n) (h : P.source v) : Measurable (F v) ∧ ∀ z, ‖F v z‖ ≤ R := by
    simp only [F,dite_eq_left h]
    constructor
    · apply Measurable.of_eval
      intro k
      unfold digitValue
      apply Measurable.tsum
      intro j
      apply Measurable.mul_const
      apply (measurable_of_finite (fun p => (E v (P.wire v h) (base v p) k:ℝ))).comp
      have hfirst : Measurable (fun z : Inputs G (fun i => Block (a i))
          (fun w => Block (outputDim G a c w)) v => fun i : G.raw v => enc i (z.1 i) j) :=
        Measurable.of_eval fun i => (hm i j).comp ((measurable_pi_apply i).comp measurable_fst)
      exact hfirst.prodMk measurable_const
    · intro z
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ R)).mpr
      intro k
      let u := grd v h z k
      have hu := digit_summable hρ.le hρ₁ u
      change ‖digitValue ρ u‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun j => by positivity)]
      calc
        _ ≤ ∑' j : ℕ, (M:ℝ)*ρ^j := hu.tsum_le_tsum
          (fun j => mul_le_mul_of_nonneg_right (by exact_mod_cast (u j).isLt.le) (pow_nonneg hρ.le _))
          ((summable_geometric_of_lt_one hρ.le hρ₁).mul_left _)
        _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ.le hρ₁]; rfl
  have hFY (v : Fin n) (h : P.source v) (x : Source a) (_ : x ∈ Good) :
      F v (ports G v x (Y x)) = Y x v := by
    simp only [F,Y,dite_eq_left h,dite_eq_left (P.wire v h)]
    funext k
    apply congrArg (digitValue (p := M) ρ)
    funext j
    unfold grd tag W
    rw [run_ports]
    apply congrArg (fun p => E v (P.wire v h) (base v p) k)
    apply Prod.ext
    · rfl
    · funext w
      exact (Finset.notMem_empty w.val (P.root v h ▸ w.property)).elim
  have hterm (x : Source a) (_ : x ∈ Good) (v : DemandGate G) (k : Fin (outputDim G a c v)) :
      Y x v k ∈ Icc (0:ℝ) 1 := by
    rw [Yt x (demandGroup_spec G v)]
    exact ⟨(formatPrefixRepresentative_mem (j := J) (NeZero.pos B) _).1,
      (formatPrefixRepresentative_mem (j := J) (NeZero.pos B) _).2.le⟩
  have hlocal (v : Fin n) (hv : ¬P.source v) (x : Source a) (hx : x ∈ Good) (y : Source a)
      (hy : y ∈ Good) :
      dist (Y x v) (Y y v) ≤ (L:ℝ)*dist (ports G v x (Y x)) (ports G v y (Y y)) := by
    let Q (z : Source a) j := ports G v (A z j) (W z j)
    let Δ := dist (ports G v x (Y x)) (ports G v y (Y y))
    rw [show (L:ℝ) = C/(1/2) by
      change ((Real.toNNReal (2*C):NNReal):ℝ) = _
      rw [Real.coe_toNNReal _ (by positivity)]
      ring]
    apply prefix_lipschitz hρ hρ₁ (by norm_num : (0:ℝ) < 1/2) hC dist_nonneg (Q x) (Q y)
    · intro j h
      have hw' (l : ℕ) (hl : l < j) : W x l v = W y l v := by
        change run G base (A x l) v = run G base (A y l) v
        rw [run_ports,run_ports]
        exact congrArg (base v) (h l hl)
      apply (dist_pi_le_iff (mul_nonneg hC (pow_nonneg hρ.le _))).mpr
      intro k
      by_cases hT : G.demand v = none
      · simp only [Y,dite_eq_left hT]
        exact (digit_prefix_upper hρ.le hρ₁ (x := tag x v hT k) (y := tag y v hT k)
          (fun l hl => congrArg (fun z => E v hT z k) (hw' l hl))).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.le _))
      · let v' : DemandGate G := ⟨v, (Option.isSome_iff_ne_none).mpr hT⟩
        let i := demandGroup G v'
        let k' := Fin.cast (m := a i) (by simp [outputDim,v',i,demandGroup_spec G v']) k
        have hxy (h : ℕ) (hh : h ≤ J) (hp : h+D ≤ j) :
            prefixIndex B h (x i k') = prefixIndex B h (y i k') :=
          congrArg Fin.val (congrFun (hprefix v' x y hx hy h hh fun l hl => hw' l (hl.trans_le hp)) k')
        rw [Yt x (demandGroup_spec G v'),Yt y (demandGroup_spec G v')]
        change dist (rep x i k') (rep y i k') ≤ _
        have hrep (z : Source a) : rep z i k' ∈ Icc (0:ℝ) 1 :=
          ⟨(formatPrefixRepresentative_mem (j := J) (NeZero.pos B) _).1,
            (formatPrefixRepresentative_mem (j := J) (NeZero.pos B) _).2.le⟩
        by_cases hj : j ≤ D
        · have hdist : dist (rep x i k') (rep y i k') ≤ 1 := by
            rw [Real.dist_eq,abs_le]
            exact ⟨by linarith [(hrep x).1,(hrep y).2],by linarith [(hrep x).2,(hrep y).1]⟩
          exact hdist.trans ((le_div_iff₀ (pow_pos hρ _)).mpr
            (by simpa using pow_le_pow_of_le_one hρ.le hρ₁.le hj) |>.trans
              (by rw [div_eq_mul_inv,mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ.le _)))
        · by_cases hk : J+D ≤ j
          · have he : rep x i k' = rep y i k' := by simp [rep,formatPrefixRepresentative,hxy J le_rfl hk]
            rw [he,dist_self]
            positivity
          · let h := j-D
            have hh : h ≤ J := by dsimp [h]; omega
            have hj' : h+D = j := by dsimp [h]; omega
            have he := (formatPrefixRepresentative_earlier (NeZero.pos B) (hsupp x hx i k') hh).trans
              ((hxy h hh hj'.le).trans (formatPrefixRepresentative_earlier (NeZero.pos B) (hsupp y hy i k') hh).symm)
            calc
              _ ≤ ρ^h := prefix_dist (NeZero.pos B) (hrep x) (hrep y) he
              _ = (ρ^D)⁻¹*ρ^j := by rw [← hj',pow_add]; field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ.le _)
    · intro j h
      apply Prod.ext
      · funext i
        exact (Finset.notMem_empty i.val (P.noRaw v hv ▸ i.property)).elim
      · funext w
        have ht := G.incomingWire v w w.property
        apply (E w ht).injective
        funext k
        by_contra hn
        have he := digit_disagreement_lower hρ hρ₁ hsep (x := tag x w ht k) (y := tag y w ht k) hn
        have hd : dist (Y x w k) (Y y w k) ≤ Δ :=
          (dist_le_pi_dist _ _ k).trans ((dist_le_pi_dist (ports G v x (Y x)).2
            (ports G v y (Y y)).2 w).trans (by dsimp [Δ]; rw [Prod.dist_eq]; exact le_max_right _ _))
        simp only [Y,dite_eq_left ht] at hd
        exact (not_lt_of_ge (he.trans hd)) h
  obtain ⟨f,hf,hrun,hclip⟩ := format_pure_realize_on P Good Y F L hF hFY hterm hlocal
  refine ⟨f,hf,?_,hclip⟩
  intro x hx v k
  rw [hrun x hx,Yt x (demandGroup_spec G v)]
  exact formatPrefixRepresentative_error (NeZero.pos B) (hsupp x hx _ _)

#print axioms Network.format_pure_common_slots

end Network
