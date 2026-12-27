import GuardGrowth.Radius
import GuardGrowth.Capacity

namespace Width.GuardGrowth

open Filter
open scoped Classical Topology Matrix.Norms.Operator BigOperators Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A matrix trimmed for all lengths together. -/
def ConnectedAt (P : Matrix I I ℕ) (s t : I) : Prop :=
  (∀ u, ∃ i : ℕ, 0 < (P ^ i) u s) ∧ (∀ v, ∃ j : ℕ, 0 < (P ^ j) t v)

theorem connector_le (P : Matrix I I ℕ) {s t u v : I} {i j : ℕ}
    (hi : 0 < (P ^ i) u s) (hj : 0 < (P ^ j) t v) (n : ℕ) :
    (P ^ n) v u ≤ (P ^ (n+(i+j))) t s := by
  rw [show n+(i+j) = j+(n+i) by omega,pow_add,pow_add P n i]
  have hl : (P ^ n) v u ≤ (P ^ n * P ^ i) v s := by
    rw [Matrix.mul_apply]
    exact (Nat.le_mul_of_pos_right _ hi).trans (Finset.single_le_sum
      (f := fun k => (P ^ n) v k * (P ^ i) k s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
  rw [Matrix.mul_apply]
  exact (hl.trans (Nat.le_mul_of_pos_left _ hj)).trans (Finset.single_le_sum
    (f := fun k => (P ^ j) t k * (P ^ n * P ^ i) k s)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))

theorem radius_le_endpoint_bound (P : Matrix I I ℕ) {s t : I}
    (hc : ConnectedAt P s t) {C b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, ((P ^ n) t s : ℝ) ≤ C * b^n) : radius P ≤ b := by
  choose a ha using hc.1
  choose d hd using hc.2
  let D := ∑ v, ∑ u, C * b^(a u+d v)
  apply gelfandRadius_le_of_bound (C := D) hb
  intro n
  apply (norm_pow_le_sum P n).trans
  simp only [D,entrySum,Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
  calc
    _ ≤ ((P ^ (n+(a u+d v))) t s : ℝ) := by exact_mod_cast connector_le P (ha u) (hd v) n
    _ ≤ _ := by simpa only [pow_add b n, mul_assoc, mul_comm (b^n)] using h (n+(a u+d v))

/-- Productive connectors transfer a bound on any tail of the accepted
counts to the whole matrix. The limsup permits periodic missing lengths. -/
theorem stationary_limsup (P : Matrix I I ℕ) (s t : I) (hc : ConnectedAt P s t) :
    limsup (nthRoot (fun n => (P ^ n) t s)) atTop = radius P := by
  let c := fun n : ℕ => (P ^ n) t s
  have hnn (n : ℕ) : 0 ≤ nthRoot c n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hle (n : ℕ) : nthRoot c n ≤ ‖complexMatrix P ^ n‖ ^ (n : ℝ)⁻¹ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (entry_le_norm_pow P n t s)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have ht := tendsto_gelfandRadius (complexMatrix P)
  have hbd : atTop.IsBoundedUnder (· ≤ ·) (nthRoot c) := by
    exact isBoundedUnder_of_eventually_le
      ((ht.eventually_le_const (lt_add_one _)).mono (fun n hn => (hle n).trans hn))
  apply le_antisymm
  · exact (limsup_le_limsup (Eventually.of_forall hle)
      (isCoboundedUnder_le_of_le atTop hnn) ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  · apply le_limsup_of_le hbd
    intro y hy
    obtain ⟨j,hj⟩ := hy.exists
    have hy0 := (hnn j).trans hj
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    have hb0 := hy0.trans_lt hb
    have hratio : ∀ᶠ n : ℕ in atTop, (c n : ℝ) / b^n ≤ 1 := by
      filter_upwards [hy,eventually_ne_atTop 0] with n hn hn0
      rw [div_le_one (pow_pos hb0 _)]
      have hp := pow_le_pow_left₀ (hnn n) (hn.trans hb.le) n
      rwa [nthRoot,Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn0] at hp
    obtain ⟨C,hC⟩ := (isBoundedUnder_of_eventually_le hratio).bddAbove_range
    exact radius_le_endpoint_bound P hc (C := C) hb0.le (fun n =>
      (div_le_iff₀ (pow_pos hb0 _)).mp (hC ⟨n,rfl⟩))

variable {A H : Type*} [Fintype A] [Fintype H] {r : A → A → Prop} {τ : ℝ}

theorem stationary_count (e : Template A I) (s t : I) (n : ℕ)
    (C : Code r (templateEdges (fun _ => e)) n s t) :
    Fintype.card (AcceptedWord (templateEdges (fun _ => e)) n s t) =
      (templateMatrix e ^ n) t s := by
  have h : matrixWord (fun _ => templateMatrix e) n = templateMatrix e ^ n := by
    clear C
    induction n with
    | zero => rfl
    | succ n ih => rw [matrixWord,ih,pow_succ']
  rw [accepted_card_eq_block C,← templateWord_block,← h]
  congr 3

noncomputable def fixedRate (e : Template A I) (s t : I) :=
  limsup (nthRoot (fun n => Fintype.card (AcceptedWord (templateEdges (fun _ => e)) n s t))) atTop

theorem fixed_rate_eq_radius (e : Template A I) (s t : I)
    (ht : ConnectedAt (templateMatrix e) s t)
    (C : ∀ n, Code r (templateEdges (fun _ => e)) n s t) :
    fixedRate e s t = radius (templateMatrix e) := by
  unfold fixedRate
  have h := funext (fun n => stationary_count e s t n (C n))
  rw [h]
  exact stationary_limsup _ _ _ ht

theorem fixed_strict (PF : PerronFrobenius I)
    (Rep : AlphabetRepresentation (H := H) r τ) (hτ : 0 < τ) (hr : ∀ a, r a a)
    (hc : ConjugateAbove τ) (e : Template A I) (s t : I)
    (ht : ConnectedAt (templateMatrix e) s t)
    (C : ∀ n, Code r (templateEdges (fun _ => e)) n s t) :
    fixedRate e s t < τ := by
  have : Nonempty I := ⟨s⟩
  rw [fixed_rate_eq_radius e s t ht C]
  apply lt_of_le_of_ne
  · apply radius_le_endpoint_bound _ ht (C := 1) hτ.le
    intro n
    rw [one_mul,← stationary_count e s t n (C n)]
    exact accepted_le_theta Rep hτ hr (C n)
  · simpa using radius_ne PF hτ hc (templateMatrix e) (n := 1) (by decide)

/-- The common gap is uniform over all templates and endpoint pairs on I. -/
theorem fixed_uniform (PF : PerronFrobenius I)
    (Rep : AlphabetRepresentation (H := H) r τ) (hτ : 0 < τ) (hr : ∀ a, r a a)
    (hc : ConjugateAbove τ) :
    ∃ B : ℝ, B < τ ∧ ∀ (e : Template A I) (s t : I), ConnectedAt (templateMatrix e) s t →
      (∀ n, Code r (templateEdges (fun _ => e)) n s t) → fixedRate e s t ≤ B := by
  let K : Finset (Template A I × I × I) := Finset.univ.filter (fun x =>
    ConnectedAt (templateMatrix x.1) x.2.1 x.2.2 ∧
    ∀ n, Code r (templateEdges (fun _ => x.1)) n x.2.1 x.2.2)
  let f := fun x : Template A I × I × I => fixedRate x.1 x.2.1 x.2.2
  by_cases h : K.Nonempty
  · refine ⟨K.sup' h f,?_,fun e s t ht C => Finset.le_sup' f
      (show (e,s,t) ∈ K from Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,C⟩)⟩
    obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' h f
    rw [he]
    obtain ⟨_,ht,C⟩ := Finset.mem_filter.mp hx
    exact fixed_strict PF Rep hτ hr hc _ _ _ ht C
  · exact ⟨0,hτ,fun e s t ht C => (h ⟨(e,s,t),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,C⟩⟩).elim⟩

#print axioms stationary_limsup
#print axioms fixed_rate_eq_radius
#print axioms fixed_uniform

end Width.GuardGrowth
