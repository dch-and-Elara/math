import Network.Regions
import Network.Quantization
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Network

open Set Filter
open scoped _root_.Topology

variable {s n : ℕ} (G : Topology s n)

abbrev DiscreteValue (d : Fin s → ℕ) (b : Fin n → ℕ) (p q : ℕ) (v : Fin n) :=
  Digits (outputBase G p q v) (outputDim G d b v)

def wireLabels {d : Fin s → ℕ} {b : Fin n → ℕ} {p q : ℕ} {v : Fin n}
    (h : G.demand v = none) : DiscreteValue G d b p q v ≃ Digits q (b v) where
  toFun x k := Fin.cast (by simp [outputBase, h]) (x (Fin.cast (by simp [outputDim, h]) k))
  invFun x k := Fin.cast (by simp [outputBase, h]) (x (Fin.cast (by simp [outputDim, h]) k))
  left_inv := by intro x; funext k; simp
  right_inv := by intro x; funext k; simp

def demandLabels {d : Fin s → ℕ} {b : Fin n → ℕ} {p q : ℕ} {v : Fin n} {i : Fin s}
    (h : G.demand v = some i) : DiscreteValue G d b p q v ≃ Digits p (d i) where
  toFun x k := Fin.cast (by simp [outputBase, h]) (x (Fin.cast (by simp [outputDim, h]) k))
  invFun x k := Fin.cast (by simp [outputBase, h]) (x (Fin.cast (by simp [outputDim, h]) k))
  left_inv := by intro x; funext k; simp
  right_inv := by intro x; funext k; simp

theorem demandLabels_wanted {d : Fin s → ℕ} {b : Fin n → ℕ} {p q : ℕ}
    {v : Fin n} {i : Fin s} (h : G.demand v = some i) (x : ∀ i, Digits p (d i)) :
    demandLabels G (b := b) (q := q) h (discreteWanted G h x) = x i := by
  funext k
  simp [demandLabels, discreteWanted]

theorem digits_card (p k : ℕ) : Fintype.card (Digits p k) = p ^ k := by
  simp [Digits]

set_option maxHeartbeats 1000000 in
/-- Change source and wire alphabets by injections in their respective directions.
    Terminal outputs are decoded with the source injection's left inverse. -/
theorem discrete_resize
    {d d' : Fin s → ℕ} {b b' : Fin n → ℕ} {p q p' q' : ℕ}
    [NeZero p'] [NeZero q] (f : Discrete G d b p q) (hf : ZeroError G f)
    (hsource : ∀ i, p' ^ d' i ≤ p ^ d i)
    (hwire : ∀ v, G.demand v = none → q ^ b v ≤ q' ^ b' v) :
    ∃ g : Discrete G d' b' p' q', ZeroError G g := by
  classical
  have hA (i : Fin s) : Nonempty (Digits p' (d' i) ↪ Digits p (d i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [digits_card] using hsource i)
  have hW (v : Fin n) (h : G.demand v = none) : Nonempty (Digits q (b v) ↪ Digits q' (b' v)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [digits_card] using hwire v h)
  let embedRaw (i : Fin s) := (hA i).some
  let wireEnc (v : Fin n) (h : G.demand v = none) :
      DiscreteValue G d b p q v ↪ DiscreteValue G d' b' p' q' v :=
    (wireLabels G h).toEmbedding.trans ((hW v h).some.trans (wireLabels G h).symm.toEmbedding)
  let wireDec (v : Fin n) (h : G.demand v = none) (z : DiscreteValue G d' b' p' q' v) :
      DiscreteValue G d b p q v :=
    (wireLabels G h).symm (Function.invFun (hW v h).some (wireLabels G h z))
  have hl (v : Fin n) (h : G.demand v = none) (z : DiscreteValue G d b p q v) :
      wireDec v h (wireEnc v h z) = z := by
    simp only [wireDec, wireEnc, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply]
    have hh := Function.leftInverse_invFun (hW v h).some.injective
      (wireLabels G (p := p) (q := q) h z)
    exact (congrArg (wireLabels G h).symm hh).trans (Equiv.symm_apply_apply _ _)
  let sink (v : Fin n) (i : Fin s) (hi : G.demand v = some i) (z : DiscreteValue G d b p q v) :
      DiscreteValue G d' b' p' q' v :=
    (demandLabels G hi).symm (Function.invFun (embedRaw i) (demandLabels G hi z))
  let enc (v : Fin n) (z : DiscreteValue G d b p q v) : DiscreteValue G d' b' p' q' v :=
    if h : G.demand v = none then wireEnc v h z else
      sink v _ (Classical.choose_spec (Option.ne_none_iff_exists'.mp h)) z
  have henc (v : Fin n) {i : Fin s} (hi : G.demand v = some i) (z : DiscreteValue G d b p q v) :
      enc v z = sink v i hi z := by
    let h : G.demand v ≠ none := by simp [hi]
    have he := Option.some.inj ((Classical.choose_spec (Option.ne_none_iff_exists'.mp h)).symm.trans hi)
    rw [show enc v z = sink v _ (Classical.choose_spec (Option.ne_none_iff_exists'.mp h)) z
      from dite_eq_right h]
    congr
  let g : Discrete G d' b' p' q' := fun v inp => enc v
    (f v (fun i => embedRaw i (inp.1 i), fun w => wireDec w (G.incomingWire v w w.property) (inp.2 w)))
  refine ⟨g, fun x v i hv => ?_⟩
  let y (i : Fin s) := embedRaw i (x i)
  have hrun (v : Fin n) : run G g x v = enc v (run G f y v) := by
    apply run_unique
    intro w
    rw [run_ports G f y w]
    change enc w (f w (ports G w y (run G f y))) =
      enc w (f w (fun j => y j, fun j : G.incoming w =>
        wireDec j (G.incomingWire w j j.property) (enc j (run G f y j))))
    congr 2
    apply Prod.ext
    · rfl
    · funext j
      change run G f y j = wireDec j _ (enc j (run G f y j))
      rw [show enc j (run G f y j) = wireEnc j (G.incomingWire w j j.property) (run G f y j)
        from dite_eq_left (G.incomingWire w j j.property)]
      exact (hl j _ _).symm
  rw [hrun, hf y v i hv, henc v hv]
  apply (demandLabels G hv).injective
  rw [demandLabels_wanted]
  simp only [sink, Equiv.apply_symm_apply, demandLabels_wanted]
  exact Function.leftInverse_invFun (embedRaw i).injective (x i)

variable {d : Fin s → ℕ} {b : Fin n → ℕ} {p q : ℕ}

noncomputable def discreteParallel (f : Discrete G d b p q) (k : ℕ) :
    Discrete G (fun i => k*d i) (fun v => k*b v) p q := fun v z j =>
  let i := ((replicatedCoord G k v).symm j).1
  let l := ((replicatedCoord G k v).symm j).2
  f v (fun a t => z.1 a (finProdFinEquiv (i,t)),
    fun w t => z.2 w (replicatedCoord G k w (i,t))) l

theorem discreteParallel_run (f : Discrete G d b p q) (k : ℕ)
    (x : ∀ a, Digits p (k*d a)) (i : Fin k) (v : Fin n) (l : Fin (outputDim G d b v)) :
    run G (discreteParallel G f k) x v (replicatedCoord G k v (i,l)) =
      run G f (fun a t => x a (finProdFinEquiv (i,t))) v l := by
  induction v using (measure (fun v : Fin n => v.val)).wf.induction with
  | h v ih =>
    rw [run_ports G (discreteParallel G f k) x v,
      run_ports G f (fun a t => x a (finProdFinEquiv (i,t))) v]
    simp only [discreteParallel, Equiv.symm_apply_apply]
    congr 2
    funext w t
    exact ih w (G.earlier v w w.property) t

theorem discreteParallel_exact (f : Discrete G d b p q) (hf : ZeroError G f) (k : ℕ) :
    ZeroError G (discreteParallel G f k) := by
  intro x v i hv
  funext j
  obtain ⟨⟨a,l⟩, rfl⟩ := (replicatedCoord G k v).surjective j
  rw [discreteParallel_run, hf (fun a' t => x a' (finProdFinEquiv (a,t))) v i hv]
  unfold discreteWanted
  apply congrArg (fun j => Fin.cast (m := outputBase G p q v) (by simp [outputBase, hv]) (x i j))
  apply Fin.ext
  simp only [replicatedCoord, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  change l.val + d i * a.val = l.val + outputDim G d b v * a.val
  simp [outputDim, hv]

def DiscreteRates : Set (Rate G) :=
  {u | ∃ (d : Fin s → ℕ) (b : Fin n → ℕ) (N : ℝ) (_ : 0 < N) (g : Discrete G d b 2 2),
    ZeroError G g ∧ u = normalized G d b N}

def DiscreteRegion : Set (Rate G) := closure (DiscreteRates G)

def DiscreteLimits : Set (Rate G) :=
  {u | ∃ (d : ℕ → Fin s → ℕ) (b : ℕ → Fin n → ℕ) (N : ℕ → ℝ),
    (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
    (∀ j, ∃ f : Discrete G (d j) (b j) 2 2, ZeroError G f) ∧
    Tendsto (fun j => normalized G (d j) (b j) (N j)) atTop (𝓝 u)}

/-- The finite binary rate model gives exactly the closed growing-block region. -/
theorem discrete_region_eq_closure_limits : DiscreteRegion G = closure (DiscreteLimits G) := by
  apply le_antisymm
  · apply closure_mono
    rintro u ⟨d,b,N,hN,f,hf,rfl⟩
    let k (j : ℕ) := j+1
    have hk (j : ℕ) : (0 : ℝ) < k j := by dsimp [k]; positivity
    refine ⟨fun j i => k j*d i, fun j v => k j*b v, fun j => (k j : ℝ)*N,
      fun j => mul_pos (hk j) hN, ?_, fun j => ⟨discreteParallel G f (k j),
        discreteParallel_exact G f hf (k j)⟩, ?_⟩
    · have ht : Tendsto (fun j : ℕ => (k j : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact ht.atTop_mul_const hN
    · have h (j : ℕ) : normalized G (fun i => k j*d i) (fun w => k j*b w) ((k j : ℝ)*N) =
          normalized G d b N := by
        apply Prod.ext <;> funext i <;> simp only [normalized, Nat.cast_mul] <;>
          exact mul_div_mul_left _ _ (hk j).ne'
      simp only [h, tendsto_const_nhds]
  · apply closure_minimal _ isClosed_closure
    rintro u ⟨d,b,N,hN,_,hf,hu⟩
    apply mem_closure_of_tendsto hu
    exact Eventually.of_forall fun j =>
      ⟨d j, b j, N j, hN j, (hf j).choose, (hf j).choose_spec, rfl⟩

noncomputable def scaleSource (α : ℝ) (u : Rate G) : Rate G :=
  (fun i => α * u.1 i, u.2)

theorem continuous_scaleSource (α : ℝ) : Continuous (scaleSource G α) := by
  have h (i : Fin s) : Continuous (fun u : Rate G => α * u.1 i) :=
    continuous_const.mul ((continuous_apply i).comp (Continuous.fst continuous_id))
  exact (continuous_pi h).prodMk continuous_snd

theorem scaleSource_mul (u : Rate G) (α β : ℝ) :
    scaleSource G α (scaleSource G β u) = scaleSource G (α*β) u := by
  apply Prod.ext
  · funext i
    simp [scaleSource, mul_assoc]
  · rfl

theorem scaleSource_one (u : Rate G) : scaleSource G 1 u = u := by
  rcases u with ⟨a,b⟩
  simp [scaleSource]

#print axioms Network.discrete_resize
#print axioms Network.discreteParallel_exact
#print axioms Network.discrete_region_eq_closure_limits

end Network
