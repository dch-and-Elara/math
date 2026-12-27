import Network.FormatPureDigits
import Network.DiscreteRates

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal

variable {s n : ℕ} {G : Topology s n}

/-- Finite interval exact rates with bounded Borel pure sources and
    Lipschitz gates on the actual downstream wire inputs. -/
def FormatPureExactRates (P : FormatPureSources G) : Set (Rate G) :=
  {u | ∃ (d : Fin s → ℕ) (b : Fin n → ℕ) (N : ℝ) (_ : 0 < N) (f : Analog G d b)
      (R : ℝ) (L : Fin n → NNReal), 0 ≤ R ∧ Exact G (Icc 0 1) f ∧
      (∀ v, P.source v → Measurable (f v) ∧ ∀ z, ‖f v z‖ ≤ R) ∧
      (∀ v, ¬ P.source v → LipschitzWith (L v) (f v)) ∧ u = normalized G d b N}

private theorem format_pure_mesh_scaled_rates (d : Fin s → ℕ) (b : Fin n → ℕ) {a : ℝ}
    (ha : 0 < a) (t : ℕ) :
    Tendsto (fun j : ℕ => normalized G (fun i => (j+1)*d i) (fun v => (j+1+t)*b v)
      (((j:ℝ)+1)*a)) atTop (𝓝 (normalized G d b a)) := by
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    have he (j : ℕ) : (normalized G (fun i => (j+1)*d i) (fun v => (j+1+t)*b v)
        (((j:ℝ)+1)*a)).1 i = (d i:ℝ)/a := by
      dsimp [normalized]
      push_cast
      exact mul_div_mul_left _ _ (by positivity)
    exact tendsto_const_nhds.congr (fun j => (he j).symm)
  · apply tendsto_pi_nhds.mpr
    intro v
    have hε : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := ((hε.const_mul (t:ℝ)).const_add 1).mul_const ((b v:ℝ)/a)
    simp only [mul_zero, add_zero, one_mul] at h
    apply h.congr
    intro j
    dsimp [normalized]
    push_cast
    have hJ : ((j:ℝ)+1) ≠ 0 := by positivity
    field_simp

theorem format_pure_discrete_achievable (P : FormatPureSources G) :
    DiscreteRegion G ⊆ closure (FormatPureExactRates P) := by
  apply closure_minimal _ isClosed_closure
  rintro u ⟨d,b,N,hN,f,hf,rfl⟩
  apply mem_closure_of_tendsto (format_pure_mesh_scaled_rates d b hN 2)
  refine Eventually.of_forall fun j => ?_
  let t := j+1
  have ht : 0 < t := Nat.succ_pos j
  let p := 2^(t+2)
  let M := 2^t
  have hpos : 1 < p := one_lt_pow (by decide) (by omega)
  have hsep : 2*M+1 ≤ p := by
    have h₁ : 0 < M := Nat.two_pow_pos t
    have h₂ : p = M*4 := pow_add 2 t 2
    omega
  let k := t*(t+2)
  have hsource (i : Fin s) : p^(t*d i) ≤ 2^(k*d i) := by
    simp only [p, k, ← pow_mul]
    ring_nf
    rfl
  have hwire (v : Fin n) (_ : G.demand v = none) : 2^(k*b v) ≤ M^((t+2)*b v) := by
    simp only [M, k, ← pow_mul, mul_assoc]
    rfl
  let : NeZero p := ⟨(zero_lt_one.trans hpos).ne'⟩
  obtain ⟨g,hg⟩ := discrete_resize G (discreteParallel G f k) (discreteParallel_exact G f hf k) hsource hwire
  obtain ⟨F,hF,hs,hL⟩ := format_pure_interval_digits P hpos hsep g hg
  let ρ := (p:ℝ)⁻¹
  have hρ : ρ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hpos)
  exact ⟨_,_,_,by positivity,F,(M:ℝ)/(1-ρ),fun _ => Real.toNNReal (2*max 1 ((M:ℝ)/(1-ρ))),
    div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hρ.le),hF,hs,hL,rfl⟩

theorem format_pure_discrete_converse (P : FormatPureSources G) :
    closure (FormatPureExactRates P) ⊆ DiscreteRegion G := by
  apply closure_minimal _ isClosed_closure
  rintro u ⟨d,b,N,hN,f,R,L,hR,hf,hs,hL,rfl⟩
  let M : ℝ := 1+∑ v, 2*(L v:ℝ)
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by positivity))
  have hLM (v : Fin n) : 2*(L v:ℝ) ≤ M :=
    (Finset.single_le_sum (f := fun w => 2*(L w:ℝ)) (fun _ _ => by positivity) (Finset.mem_univ v)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hMpos : 0 < M^n := pow_pos (zero_lt_one.trans_le hM) _
  let C := 4*(M^n)^2*(2*R)
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (2*C+2*M^n+3) (by norm_num : (1:ℝ) < 2)
  apply mem_closure_of_tendsto (format_pure_mesh_scaled_rates d b hN t)
  refine Eventually.of_forall fun j => ?_
  let p := 2^(j+1)
  let r := (p:ℝ)⁻¹
  let η := r/(4*M^n)
  have hp : 0 < p := Nat.two_pow_pos _
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hr : 0 < r := inv_pos.mpr hp'
  have hη : 0 < η := by positivity
  let : NeZero p := ⟨hp.ne'⟩
  let a (i : Fin p) : ℝ := i.val / (p:ℝ)
  have ha (i : Fin p) : a i ∈ Icc 0 1 :=
    ⟨by dsimp [a]; positivity, (div_le_one hp').mpr (by exact_mod_cast i.isLt.le)⟩
  have hsep (i j : Fin p) (hij : i ≠ j) : r ≤ dist (a i) (a j) := by
    rw [Real.dist_eq, show a i-a j = ((i.val:ℝ)-j.val)/p by dsimp [a]; ring, abs_div, abs_of_pos hp']
    rw [show r = 1/(p:ℝ) from (one_div _).symm]
    apply div_le_div_of_nonneg_right _ hp'.le
    have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hn with h | h
    · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_abs.mpr (Or.inr (by linarith))
    · have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_abs.mpr (Or.inl (by linarith))
  have hsrc (x : ∀ i, Digits p (d i)) (v : Fin n) (hv : P.source v) :
      dist (run G f (fun i k => a (x i k)) v) (run G f 0 v) ≤ 2*R := by
    rw [run_ports G f, run_ports G f]
    have hx := (hs v hv).2 (ports G v (fun i k => a (x i k)) (run G f (fun i k => a (x i k))))
    have hb := (hs v hv).2 (ports G v 0 (run G f 0))
    exact (dist_le_norm_add_norm _ _).trans (by linarith)
  obtain ⟨F,hF⟩ := format_pure_finite_resolution P f hL hM hLM (by positivity : 0 ≤ 2*R) hη a hsep 0 hsrc
  let m := ⌈M^n*(2*R+η)/η⌉₊
  have hF' : ZeroError G F := by
    intro x v i hv
    apply hF x v i hv
    rw [hf _ (fun i k => ha (x i k)) v i hv, dist_self, zero_add]
    rw [show M^n*η = r/4 by dsimp [η]; field_simp]
    linarith
  have hm : (m:ℝ) ≤ C*p+M^n+1 := by
    have h₀ : 0 ≤ M^n*(2*R+η)/η := by positivity
    apply (Nat.ceil_lt_add_one h₀).le.trans
    have he : M^n*(2*R+η)/η = C*p+M^n := by dsimp [C,η,r]; field_simp
    rw [he]
  have hwire : 2*m+1 ≤ 2^(j+1+t) := by
    have he : (1:ℝ) ≤ p := by exact_mod_cast hp
    have hh : (2*m+1:ℝ) ≤ (2*C+2*M^n+3)*p := by
      nlinarith [mul_nonneg (show 0 ≤ 2*M^n+3 by positivity) (sub_nonneg.mpr he)]
    have h := hh.trans (mul_le_mul_of_nonneg_right ht.le hp'.le)
    have h' : (2*m+1:ℝ) ≤ (2:ℝ)^(j+1+t) := by simpa [p,pow_add,mul_comm] using h
    exact_mod_cast h'
  let : NeZero (2*m+1) := ⟨by omega⟩
  obtain ⟨g,hg⟩ := discrete_resize G (d' := fun i => (j+1)*d i) (b' := fun v => (j+1+t)*b v)
    (p' := 2) (q' := 2) F hF'
    (fun i => by simp only [p, ← pow_mul]; rfl)
    (fun v _ => (Nat.pow_le_pow_left hwire _).trans_eq (by rw [← pow_mul]))
  exact ⟨_,_,_,by positivity,g,hg,rfl⟩

/-- The pure-source interval exact region equals the ordinary discrete
    zero-error region on the same DAG. -/
theorem format_pure_exact_region (P : FormatPureSources G) :
    closure (FormatPureExactRates P) = DiscreteRegion G :=
  le_antisymm (format_pure_discrete_converse P) (format_pure_discrete_achievable P)

#print axioms Network.format_pure_exact_region

/-- The constants are shared by the growing-block sequence. -/
def FormatPureExactLimits (P : FormatPureSources G) : Set (Rate G) :=
  {u | ∃ (d : ℕ → Fin s → ℕ) (b : ℕ → Fin n → ℕ) (N : ℕ → ℝ)
      (R : ℝ) (L : Fin n → NNReal), 0 ≤ R ∧ (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
      (∀ j, ∃ f : Analog G (d j) (b j), Exact G (Icc 0 1) f ∧
        (∀ v, P.source v → Measurable (f v) ∧ ∀ z, ‖f v z‖ ≤ R) ∧
        (∀ v, ¬ P.source v → LipschitzWith (L v) (f v))) ∧
      Tendsto (fun j => normalized G (d j) (b j) (N j)) atTop (𝓝 u)}

private theorem format_pure_parallel (P : FormatPureSources G) {d : Fin s → ℕ} {b : Fin n → ℕ}
    (f : Analog G d b) {R : ℝ} (hR : 0 ≤ R) (L : Fin n → NNReal)
    (hs : ∀ v, P.source v → Measurable (f v) ∧ ∀ z, ‖f v z‖ ≤ R)
    (hL : ∀ v, ¬ P.source v → LipschitzWith (L v) (f v)) (k : ℕ) :
    (∀ v, P.source v → Measurable (parallel G f k v) ∧ ∀ z, ‖parallel G f k v z‖ ≤ R) ∧
    (∀ v, ¬ P.source v → LipschitzWith (L v) (parallel G f k v)) := by
  classical
  constructor
  · intro v hv
    constructor
    · apply Measurable.of_eval
      intro j
      obtain ⟨⟨i,l⟩, rfl⟩ := (replicatedCoord G k v).surjective j
      simp only [parallel, Equiv.symm_apply_apply]
      exact (measurable_pi_apply l).comp ((hs v hv).1.comp
        ((Measurable.of_eval fun a => Measurable.of_eval fun t =>
          (measurable_pi_apply (finProdFinEquiv (i,t))).comp ((measurable_pi_apply a).comp measurable_fst)).prodMk
        (Measurable.of_eval fun w => Measurable.of_eval fun t =>
          (measurable_pi_apply (replicatedCoord G k w (i,t))).comp ((measurable_pi_apply w).comp measurable_snd))))
    · intro z
      apply (pi_norm_le_iff_of_nonneg hR).mpr
      intro j
      obtain ⟨⟨i,l⟩, rfl⟩ := (replicatedCoord G k v).surjective j
      simp only [parallel, Equiv.symm_apply_apply]
      exact (norm_le_pi_norm _ _).trans ((hs v hv).2 _)
  · let g : Analog G d b := fun v z => if P.source v then 0 else f v z
    have hg : Gains G L g := by
      intro v
      by_cases hv : P.source v
      · apply LipschitzWith.of_dist_le_mul
        intro x y
        simp only [g, ite_eq_left hv, dist_self]
        positivity
      · simpa only [g, ite_eq_right hv] using hL v hv
    intro v hv
    have he : parallel G f k v = parallel G g k v := by funext z j; simp [parallel, g, hv]
    rw [he]
    exact parallel_gains G g hg k v

theorem format_pure_exact_growing_region (P : FormatPureSources G) :
    closure (FormatPureExactLimits P) = DiscreteRegion G := by
  rw [← format_pure_exact_region P]
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro u ⟨d,b,N,R,L,hR,hN,_,hf,hu⟩
    apply mem_closure_of_tendsto hu
    filter_upwards [] with j
    obtain ⟨f,he,hs,hL⟩ := hf j
    exact ⟨d j,b j,N j,hN j,f,R,L,hR,he,hs,hL,rfl⟩
  · apply closure_mono
    rintro u ⟨d,b,N,hN,f,R,L,hR,hf,hs,hL,rfl⟩
    let k (j : ℕ) := j+1
    have hk (j : ℕ) : 0 < (k j:ℝ) := by dsimp [k]; positivity
    refine ⟨fun j i => k j*d i,fun j v => k j*b v,fun j => (k j:ℝ)*N,R,L,hR,
      fun j => mul_pos (hk j) hN,?_,fun j => ⟨parallel G f (k j),parallel_exact G f hf _,
        format_pure_parallel P f hR L hs hL (k j)⟩,?_⟩
    · exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hN
    · have he (j : ℕ) : normalized G (fun i => k j*d i) (fun v => k j*b v) ((k j:ℝ)*N) =
          normalized G d b N := by
        apply Prod.ext <;> funext i <;> simp only [normalized, Nat.cast_mul] <;>
          exact mul_div_mul_left _ _ (hk j).ne'
      simp only [he, tendsto_const_nhds]

#print axioms Network.format_pure_exact_growing_region

end Network
