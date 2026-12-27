import Network.SourceAlphabet

namespace Network
open Set Filter Finset
open scoped _root_.Topology

variable {s n : ℕ} (G : Topology s n)

namespace FiniteCode

variable {G} {d : Fin s → ℕ} {b : Fin n → ℕ}

noncomputable def binary (g : Discrete G d b 2 2) : FiniteCode G where
  X i := Digits 2 (d i)
  W v := DiscreteValue G d b 2 2 v
  nw := by
    intro v
    have he : outputBase G 2 2 v = 2 := by unfold outputBase; cases G.demand v <;> rfl
    unfold DiscreteValue
    rw [he]
    infer_instance
  terminal v := (demandLabels G (demandGroup_spec G v)).symm
  gates := g

theorem binary_error (g : Discrete G d b 2 2) :
    (binary g).error = binaryBlockError G g := by
  classical
  have h (x : BinarySources d) : (binary g).success x ↔ BinarySuccess G g x := by
    have he (v : DemandGate G) : (binary g).terminal v (x (demandGroup G v)) =
        discreteWanted G (b := b) (M := 2) (demandGroup_spec G v) x := by
      apply (demandLabels G (demandGroup_spec G v)).injective
      exact (Equiv.apply_symm_apply _ _).trans (demandLabels_wanted G _ x).symm
    unfold success BinarySuccess
    simp only [he]
    rfl
  have hb : (binary g).bad = univ.filter fun x => ¬BinarySuccess G g x := by
    ext x
    have h1 : x ∈ (binary g).bad ↔ ¬ (binary g).success x := by simp [bad]
    have h2 (y : BinarySources d) : y ∈ univ.filter (fun x => ¬BinarySuccess G g x) ↔
        ¬BinarySuccess G g y := by simp
    exact h1.trans ((not_congr (h x)).trans (h2 x).symm)
  unfold error binaryBlockError
  rw [hb]
  rfl

theorem binary_rate (g : Discrete G d b 2 2) (N : ℝ) :
    (binary g).rate N = normalized G d b N := by
  have h (k : ℕ) : Real.logb 2 (Fintype.card (Digits 2 k)) = k := by
    rw [digits_card,Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one]
  apply Prod.ext
  · exact funext fun i => congrArg (fun x => x / N) (h (d i))
  · funext w
    change Real.logb 2 (Fintype.card (DiscreteValue G d b 2 2 w)) / N = _
    rw [Fintype.card_congr (wireLabels G w.property),h]
    rfl

theorem rounded_rates {F : ℕ → FiniteCode G} {N : ℕ → ℝ} {u : Rate G}
    (hN : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    (hu : Tendsto (fun j => (F j).rate (N j)) atTop (𝓝 u)) :
    Tendsto (fun j => normalized G (F j).d (F j).b (N j)) atTop (𝓝 u) := by
  have hc {x y : ℕ → ℝ} {v : ℝ} (h : Tendsto (fun j => x j / N j) atTop (𝓝 v))
      (hround : ∀ j, |y j - x j| ≤ 1) : Tendsto (fun j => y j / N j) atTop (𝓝 v) := by
    have hh := scaled_slot_tendsto (x := x) (y := y) zero_lt_one zero_lt_one hN ht h
    simpa only [one_mul,div_one,inv_one] using hh (by simpa using hround)
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    apply hc (x := fun j => Real.logb 2 (Fintype.card ((F j).X i)))
      (y := fun j => ((F j).d i : ℝ)) (tendsto_pi_nhds.mp hu.fst_nhds i)
    intro j
    exact Nat.abs_floor_sub_le (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast (Fintype.card_pos (α := (F j).X i))))
  · apply tendsto_pi_nhds.mpr
    intro w
    apply hc (x := fun j => Real.logb 2 (Fintype.card ((F j).W w)))
      (y := fun j => ((F j).b w : ℝ)) (tendsto_pi_nhds.mp hu.snd_nhds w)
    intro j
    let x := Real.logb 2 (Fintype.card ((F j).W w))
    have hx : 0 ≤ x := Real.logb_nonneg (by norm_num)
      (by exact_mod_cast (Fintype.card_pos (α := (F j).W w)))
    change |(⌈x⌉₊ : ℝ) - x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil _))]
    linarith [Nat.ceil_lt_add_one hx]

end FiniteCode

/-- The two choices of mode require zero error at every block or
    vanishing error along the sequence, respectively. -/
def FiniteAlphabetLimits (exactMode : Bool) : Set (Rate G) :=
  {u | ∃ (F : ℕ → FiniteCode G) (N : ℕ → ℝ), (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
    (if exactMode then ∀ j, (F j).error = 0 else Tendsto (fun j => (F j).error) atTop (𝓝 0)) ∧
    Tendsto (fun j => (F j).rate (N j)) atTop (𝓝 u)}

private theorem binary_zero_of_error {d : Fin s → ℕ} {b : Fin n → ℕ} (g : Discrete G d b 2 2)
    (h : binaryBlockError G g ≤ 0) : ZeroError G g := by
  classical
  let B := univ.filter fun x => ¬BinarySuccess G g x
  have hB : B.card = 0 := by
    by_contra! hh
    have hn : (0:ℝ) < B.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh)
    exact h.not_gt (div_pos hn (Nat.cast_pos.mpr Fintype.card_pos))
  intro x v i hi
  have hx : BinarySuccess G g x := by
    by_contra hx
    exact (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩ : 0 < B.card).ne' hB
  let w : DemandGate G := ⟨v,by simp [hi]⟩
  exact (hx w).trans (discreteWanted_unique G (demandGroup_spec G w) hi x)

theorem finite_zero_limits : FiniteAlphabetLimits G true = DiscreteLimits G := by
  apply Set.Subset.antisymm
  · rintro u ⟨F,N,hN,ht,he,hr⟩
    simp only [ite_true] at he
    refine ⟨fun j => (F j).d, fun j => (F j).b,N,hN,ht,fun j => ?_,
      FiniteCode.rounded_rates hN ht hr⟩
    obtain ⟨g,hg⟩ := (F j).binary_restriction
    rw [he j,mul_zero] at hg
    exact ⟨g,binary_zero_of_error G g hg⟩
  · rintro u ⟨d,b,N,hN,ht,hg,hr⟩
    choose g he using hg
    refine ⟨fun j => FiniteCode.binary (g j),N,hN,ht,?_,?_⟩
    · simp only [ite_true,FiniteCode.binary_error]
      exact fun j => binaryBlockError_exact G _ (he j)
    · simpa only [FiniteCode.binary_rate] using hr

theorem finite_vanishing_limits : FiniteAlphabetLimits G false = DiscreteVanishingLimits G := by
  apply Set.Subset.antisymm
  · rintro u ⟨F,N,hN,ht,he,hr⟩
    change Tendsto (fun j => (F j).error) atTop (𝓝 0) at he
    choose g hg using fun j => (F j).binary_restriction
    refine ⟨fun j => (F j).d,fun j => (F j).b,N,g,hN,ht,?_,FiniteCode.rounded_rates hN ht hr⟩
    have h := he.const_mul ((2:ℝ)^s)
    rw [mul_zero] at h
    exact squeeze_zero (fun j => by unfold binaryBlockError; positivity) hg h
  · rintro u ⟨d,b,N,g,hN,ht,he,hr⟩
    refine ⟨fun j => FiniteCode.binary (g j),N,hN,ht,?_,?_⟩
    · change Tendsto (fun j => (FiniteCode.binary (g j)).error) atTop (𝓝 0)
      simpa only [FiniteCode.binary_error] using he
    · simpa only [FiniteCode.binary_rate] using hr

theorem finite_alphabet_regions :
    closure (FiniteAlphabetLimits G true) = DiscreteRegion G ∧
    closure (FiniteAlphabetLimits G false) = DiscreteVanishingRegion G := by
  rw [finite_zero_limits,finite_vanishing_limits,discrete_region_eq_closure_limits]
  exact ⟨rfl,rfl⟩

#print axioms Network.finite_alphabet_regions
end Network
