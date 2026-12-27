import Network.AffineTrace

namespace Network

open Submodule Finset

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

abbrev RawCoord (d : Fin s → ℕ) := (i : Fin s) × Fin (d i)

private theorem linear_coordinate_detects {k : ℕ} (f : Block k →ₗ[ℝ] ℝ)
    (h : ∃ x, f x ≠ 0) :
    ∃ i : Fin k, f (Pi.single (M := fun _ => ℝ) i 1) ≠ 0 := by
  by_contra! hn
  obtain ⟨x,hx⟩ := h
  apply hx
  have he : x = ∑ i, x i • Pi.single (M := fun _ => ℝ) i 1 := by
    have h1 (i : Fin k) : Pi.single (M := fun _ => ℝ) i (x i) =
        x i • Pi.single (M := fun _ => ℝ) i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (LinearMap.sum_single_apply (fun _ : Fin k => ℝ) x).symm.trans
      (Finset.sum_congr rfl fun i _ => h1 i)
  rw [he, map_sum]
  simp [map_smul, hn]

theorem trace_obstructing_coordinate (R : SourceLayout G) (f : Linear G d b)
    (hno : ¬ ∃ g : Linear G d b, Exact G Set.univ (fun v => g v)) :
    ∃ i : Fin s, ∃ k : Fin (d i), ∃ ℓ : TraceResidual G d b →ₗ[ℝ] ℝ,
      (∀ z, ℓ (traceWireColumn G R f i z) = 0) ∧
        ℓ (traceRawColumn G R f i (Pi.single (M := fun _ => ℝ) k 1)) ≠ 0 := by
  have h : ¬ ∀ i, LinearMap.range (traceRawColumn G R f i) ≤
      LinearMap.range (traceWireColumn G R f i) :=
    fun hh => hno (affine_trace_linear_of_image_containments G R f hh)
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hex : ∃ x, traceRawColumn G R f i x ∉ LinearMap.range (traceWireColumn G R f i) := by
    by_contra! hh
    exact hi fun z ⟨x,hx⟩ => hx ▸ hh x
  obtain ⟨x,hx⟩ := hex
  let U := LinearMap.range (traceWireColumn G R f i)
  have hy : U.mkQ (traceRawColumn G R f i x) ≠ 0 := by
    intro hzero
    apply hx
    change traceRawColumn G R f i x ∈ U
    rwa [← U.ker_mkQ, LinearMap.mem_ker]
  obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_ne_zero ℝ hy
  let ℓ := ψ.comp U.mkQ
  obtain ⟨k,hk⟩ := linear_coordinate_detects (ℓ.comp (traceRawColumn G R f i)) ⟨x,hψ⟩
  refine ⟨i,k,ℓ,fun z => ?_, hk⟩
  have hz : U.mkQ (traceWireColumn G R f i z) = 0 := by
    rw [← LinearMap.mem_ker, U.ker_mkQ]
    exact ⟨z,rfl⟩
  simp [ℓ, hz]

set_option maxHeartbeats 1700000 in
/-- With all other coordinates fixed, simultaneous success of a frozen
    infeasible affine trace fixes the remaining coordinate uniquely. -/
theorem affine_trace_coordinate_unique (R : SourceLayout G) (f : Linear G d b)
    (bias : Values d b G) (enc : ∀ i, Block (d i) → WireBlock G R d b i)
    {i : Fin s} {k : Fin (d i)} (ℓ : TraceResidual G d b →ₗ[ℝ] ℝ)
    (hann : ∀ z, ℓ (traceWireColumn G R f i z) = 0)
    (hk : ℓ (traceRawColumn G R f i (Pi.single (M := fun _ => ℝ) k 1)) ≠ 0)
    {x y : Source d} (hx : TraceExactAt G R f bias enc x) (hy : TraceExactAt G R f bias enc y)
    (hxy : ∀ p : RawCoord d, p ≠ ⟨i,k⟩ → x p.1 p.2 = y p.1 p.2) :
    x i k = y i k := by
  classical
  let eval (z : Source d) (j : Fin s) : ℝ :=
    ℓ (traceWireColumn G R f j (enc j (z j))) + ℓ (traceRawColumn G R f j (z j))
  have hsum (z : Source d) (hz : TraceExactAt G R f bias enc z) :
      (∑ j, eval z j) + ℓ (traceBias G R f bias) = 0 := by
    have he := congrArg ℓ ((trace_exact_iff_residual G R f bias enc z).mp hz)
    simpa only [trace_residual_sum, map_add, map_sum, map_zero, eval] using he
  have hsame : ∑ j ∈ univ.erase i, eval x j = ∑ j ∈ univ.erase i, eval y j := by
    apply sum_congr rfl
    intro j hj
    have hne : j ≠ i := (mem_erase.mp hj).1
    have hs : x j = y j := funext fun l =>
      hxy ⟨j,l⟩ (fun he => hne (congrArg Sigma.fst he))
    simp [eval,hs]
  have hX := hsum x hx
  have hY := hsum y hy
  rw [← sum_erase_add _ _ (mem_univ i), hsame] at hX
  rw [← sum_erase_add _ _ (mem_univ i)] at hY
  have he : ℓ (traceRawColumn G R f i (x i)) = ℓ (traceRawColumn G R f i (y i)) := by
    simp only [eval, hann, zero_add] at hX hY
    linarith only [hX,hY]
  have hsingle : x i - y i = Pi.single k (x i k - y i k) := by
    funext l
    by_cases hl : l = k
    · subst l
      simp
    · rw [Pi.single_eq_of_ne hl]
      exact sub_eq_zero.mpr (hxy ⟨i,l⟩ (fun hh => hl (eq_of_heq (Sigma.mk.inj_iff.mp hh).2)))
  have hzero : ℓ (traceRawColumn G R f i (x i - y i)) = 0 := by simp [map_sub,he]
  rw [hsingle, show Pi.single (M := fun _ => ℝ) k (x i k - y i k) =
      (x i k - y i k) • Pi.single (M := fun _ => ℝ) k 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul, smul_eq_mul] at hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hk)

def gridSource {a : ℕ} (grid : RawCoord d → Fin a → ℝ) (x : RawCoord d → Fin a) : Source d :=
  fun i k => grid ⟨i,k⟩ (x ⟨i,k⟩)

noncomputable def affineGridWins (R : SourceLayout G) (f : Linear G d b)
    (bias : Values d b G) (enc : ∀ i, Block (d i) → WireBlock G R d b i)
    {a : ℕ} (grid : RawCoord d → Fin a → ℝ) : Finset (RawCoord d → Fin a) :=
  open Classical in
  univ.filter fun x => TraceExactAt G R f bias enc (gridSource grid x)

theorem affine_trace_grid_count (R : SourceLayout G) (f : Linear G d b)
    (bias : Values d b G) (enc : ∀ i, Block (d i) → WireBlock G R d b i)
    (hno : ¬ ∃ g : Linear G d b, Exact G Set.univ (fun v => g v))
    {a : ℕ} (grid : RawCoord d → Fin a → ℝ) (hinj : ∀ p, Function.Injective (grid p)) :
    (affineGridWins G R f bias enc grid).card ≤ a^(Fintype.card (RawCoord d)-1) := by
  classical
  obtain ⟨i,k,ℓ,hann,hk⟩ := trace_obstructing_coordinate G R f hno
  let q : RawCoord d := ⟨i,k⟩
  let Other := {p : RawCoord d // p ≠ q}
  let Wins := affineGridWins G R f bias enc grid
  let proj (x : Wins) : Other → Fin a := fun p => x.val p
  have hproj : Function.Injective proj := by
    intro x y he
    apply Subtype.ext
    funext p
    by_cases hp : p = q
    · subst p
      have hx : TraceExactAt G R f bias enc (gridSource grid x.val) :=
        (mem_filter.mp x.property).2
      have hy : TraceExactAt G R f bias enc (gridSource grid y.val) :=
        (mem_filter.mp y.property).2
      apply hinj q
      exact affine_trace_coordinate_unique G R f bias enc ℓ hann hk hx hy fun p hp => by
        change grid p (x.val p) = grid p (y.val p)
        rw [show x.val p = y.val p from congrFun he ⟨p,hp⟩]
    · exact congrFun he ⟨p,hp⟩
  have hcard := Fintype.card_le_of_injective proj hproj
  have hother : Fintype.card Other = Fintype.card (RawCoord d)-1 := by
    let e : Other ≃ ↥(univ.erase q) :=
      Equiv.subtypeEquivRight fun _ => by simp
    rw [Fintype.card_congr e, Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hother, Wins] using hcard

/-- The direct affine trace bound of 608, §5.3, on the full independent grid.
    Success may use any of the frozen traces. Ignoring each trace's extra
    domain tests only enlarges the union counted here. -/
theorem affine_traces_grid_success_probability {T a : ℕ} (ha : 0 < a)
    (R : Fin T → SourceLayout G) (f : Fin T → Linear G d b)
    (bias : Fin T → Values d b G) (enc : ∀ t i, Block (d i) → WireBlock G (R t) d b i)
    (hno : ¬ ∃ g : Linear G d b, Exact G Set.univ (fun v => g v))
    (grid : RawCoord d → Fin a → ℝ) (hinj : ∀ p, Function.Injective (grid p)) :
    open Classical in
    (((univ : Finset (Fin T)).biUnion fun t => affineGridWins G (R t) (f t) (bias t) (enc t) grid).card :
      ℝ) / Fintype.card (RawCoord d → Fin a) ≤ (T : ℝ) / a := by
  classical
  by_cases hT : T = 0
  · subst T
    simp
  have hdim : 0 < Fintype.card (RawCoord d) := by
    have : Nonempty (Fin T) := ⟨⟨0,Nat.pos_of_ne_zero hT⟩⟩
    obtain ⟨t⟩ := this
    obtain ⟨i,k,_,_,_⟩ := trace_obstructing_coordinate G (R t) (f t) hno
    exact Fintype.card_pos_iff.mpr ⟨⟨i,k⟩⟩
  let D := Fintype.card (RawCoord d)
  have hc : ((univ : Finset (Fin T)).biUnion fun t =>
      affineGridWins G (R t) (f t) (bias t) (enc t) grid).card ≤ T * a^(D-1) :=
    card_biUnion_le.trans ((sum_le_sum fun t _ =>
      affine_trace_grid_count G (R t) (f t) (bias t) (enc t) hno grid hinj).trans_eq (by simp [D]))
  have hpow : a^D = a^(D-1)*a := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ D from hdim)]
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  rw [Fintype.card_fun, Fintype.card_fin, hpow]
  push_cast
  calc
    _ ≤ ((T : ℝ) * (a : ℝ)^(D-1)) / ((a : ℝ)^(D-1)*a) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by field_simp

#print axioms Network.trace_obstructing_coordinate
#print axioms Network.affine_trace_grid_count
#print axioms Network.affine_traces_grid_success_probability

end Network
