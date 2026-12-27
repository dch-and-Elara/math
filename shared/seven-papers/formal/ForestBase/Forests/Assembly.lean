import Forests.BlockBridge
import Forests.Fractional

namespace Journal.Forests

open LabelledGraph BigOperators

variable {V W E : Type}

/-- Isomorphism of the underlying graphs, with no constraint on the label permutation. -/
def UnderlyingIso (G : LabelledGraph V E) (H : LabelledGraph W E) : Prop :=
  ∃ f : V ≃ W, ∀ u v, G.Adj (fun _ => True) u v ↔ H.Adj (fun _ => True) (f u) (f v)

private theorem swap_adj_forward {G : LabelledGraph V E} {H : LabelledGraph W E} {g h}
    {u v} (hadj : (glue G H g h).Adj (fun _ => True) u v) :
    (glue H G h g).Adj (fun _ => True) (swapVertex u) (swapVertex v) := by
  obtain ⟨e, _, huv | huv⟩ := hadj
  · refine ⟨swapEdge e, trivial, ?_⟩
    rcases glue_swap_ends G H g h e with he | he
    · exact Or.inl ⟨(congrArg Prod.fst he).trans (congrArg swapVertex huv.1),
        (congrArg Prod.snd he).trans (congrArg swapVertex huv.2)⟩
    · exact Or.inr ⟨(congrArg Prod.fst he).trans (congrArg swapVertex huv.2),
        (congrArg Prod.snd he).trans (congrArg swapVertex huv.1)⟩
  · apply adj_symm
    refine ⟨swapEdge e, trivial, ?_⟩
    rcases glue_swap_ends G H g h e with he | he
    · exact Or.inl ⟨(congrArg Prod.fst he).trans (congrArg swapVertex huv.1),
        (congrArg Prod.snd he).trans (congrArg swapVertex huv.2)⟩
    · exact Or.inr ⟨(congrArg Prod.fst he).trans (congrArg swapVertex huv.2),
        (congrArg Prod.snd he).trans (congrArg swapVertex huv.1)⟩

theorem glue_underlyingIso (G : LabelledGraph V E) (H : LabelledGraph W E) (g h) :
    UnderlyingIso (glue G H g h) (glue H G h g) := by
  refine ⟨⟨swapVertex, swapVertex, swapVertex_inv, swapVertex_inv⟩, fun u v => ⟨swap_adj_forward, ?_⟩⟩
  intro hadj
  change (glue H G h g).Adj (fun _ => True) (swapVertex u) (swapVertex v) at hadj
  simpa only [swapVertex_inv] using (swap_adj_forward (G := H) (H := G) hadj)

theorem colouring_card_le [Fintype E] {G : LabelledGraph V E} {H : LabelledGraph W E} {c r : Nat}
    (cover : G.Colouring H c) (rankBound : ∀ s : Finset E, G.Forest (· ∈ s) → s.card ≤ r) :
    Fintype.card E ≤ c * r := by
  classical
  obtain ⟨col, hc⟩ := cover
  have hclass (i : Fin c) : (Finset.univ.filter fun e => col e = i).card ≤ r :=
    rankBound _ (forest_mono (hc i).1 (by simp))
  calc
    Fintype.card E = ∑ e : E, ∑ i : Fin c, if col e = i then 1 else 0 := by
      simp [eq_comm]
    _ = ∑ i : Fin c, (Finset.univ.filter fun e => col e = i).card := by
      rw [Finset.sum_comm]
      simp only [Finset.card_filter]
    _ ≤ ∑ _ : Fin c, r := Finset.sum_le_sum fun i _ => hclass i
    _ = c * r := by simp

theorem threshold_twice (ht : 3 * k * (k - 1) / 2 < t) : 3 * (k * (k - 1)) < 2 * t := by
  rw [Nat.mul_assoc] at ht
  omega

theorem threshold_blocks (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) : 2 ≤ t := by
  have hp := Nat.mul_le_mul hk (show 1 ≤ k - 1 by omega)
  have ht' := threshold_twice ht
  omega

theorem splitValue_bounds {k t : Nat} (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    (k : ℝ) - 1 / 3 < splitValue k t ∧ splitValue k t < k := by
  let q := k - 1
  have hq : 0 < q := by dsimp [q]; omega
  have hden : 3 * t + k - 1 = 3 * t + q := by omega
  have htq : 3 * k * q < 2 * t := by simpa [q, Nat.mul_assoc] using threshold_twice ht
  have hsmall : 3 * k * q < 3 * t + q := by omega
  have hreal : (3 : ℝ) * k * q < 3 * t + q := by exact_mod_cast hsmall
  have hrealq : (0 : ℝ) < q := by exact_mod_cast hq
  have hdenpos : (0 : ℝ) < 3 * (t : ℝ) + (q : ℝ) := by positivity
  unfold splitValue
  rw [hden]
  push_cast
  constructor
  · apply (lt_div_iff₀ hdenpos).mpr
    nlinarith only [hreal]
  · apply (div_lt_iff₀ hdenpos).mpr
    have hprod : (0 : ℝ) < k * q := mul_pos (by exact_mod_cast (show 0 < k by omega)) hrealq
    nlinarith only [hprod]

theorem splitValue_ge_four_thirds (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    (4 : ℝ) / 3 ≤ splitValue k t := by
  have h := (splitValue_bounds hk ht).1
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem split_individual_exact (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t)
    (K : LabelledGraph (SplitVertex k t) (SplitLabel k t)) (hc : K.Colouring K k) :
    K.ExactColouring K k := by
  refine ⟨hc, ?_⟩
  intro c hcc
  have hle := colouring_card_le hcc (fun _ h => split_forest_card_le hk h)
  rw [card_splitLabel] at hle
  have hp : (0 : ℝ) < ((3 * t + k - 1 : Nat) : ℝ) := by
    exact_mod_cast (show 0 < 3 * t + k - 1 by omega)
  have hbound : splitValue k t ≤ c := (div_le_iff₀ hp).mpr (by exact_mod_cast hle)
  by_cases he : k ≤ c
  · exact he
  · have hr : (c : ℝ) + 1 ≤ k := by exact_mod_cast (show c + 1 ≤ k by omega)
    have hα := (splitValue_bounds hk ht).1
    linarith

def terminals (hk : 2 ≤ k) : Fin 2 → SplitVertex k t := fun i => .inl ⟨i.val, by omega⟩

def relabelG (hk : 2 ≤ k) (t : Nat) :
    LabelledGraph (EarVertex (SplitVertex k t) (SplitVertex k t)) (EarLabel (SplitLabel k t)) :=
  glue (splitG k t) (splitH k t) (terminals hk) (terminals hk)

def relabelH (hk : 2 ≤ k) (t : Nat) :
    LabelledGraph (EarVertex (SplitVertex k t) (SplitVertex k t)) (EarLabel (SplitLabel k t)) :=
  glue (splitH k t) (splitG k t) (terminals hk) (terminals hk)

theorem relabel_exactColouring (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    (relabelG hk t).ExactColouring (relabelH hk t) (k + 1) :=
  glue_exactColouring (by omega) (split_exactColouring hk ht)

theorem relabel_individual_exact (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    (relabelG hk t).ExactColouring (relabelG hk t) k ∧
      (relabelH hk t).ExactColouring (relabelH hk t) k :=
  ⟨glue_individual_exact hk (split_individual_exact hk ht _ (splitG_individual_upper hk t))
      (splitH_individual_upper k t),
    glue_individual_exact hk (split_individual_exact hk ht _ (splitH_individual_upper k t))
      (splitG_individual_upper hk t)⟩

theorem relabel_simple (hk : 2 ≤ k) (t : Nat) : (relabelG hk t).Simple ∧ (relabelH hk t).Simple :=
  ⟨glue_simple (splitG_simple k t) (splitH_simple k t), glue_simple (splitH_simple k t) (splitG_simple k t)⟩

theorem relabel_twoConnected (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    (relabelG hk t).TwoConnected ∧ (relabelH hk t).TwoConnected := by
  have hg := splitG_twoConnected hk (threshold_blocks hk ht)
  have hh := splitH_twoConnected hk (show 1 ≤ t from (by decide : 1 ≤ 2).trans (threshold_blocks hk ht))
  have hne : terminals (t := t) hk 0 ≠ terminals hk 1 := by simp [terminals]
  exact ⟨glue_twoConnected hg hh hne hne, glue_twoConnected hh hg hne hne⟩

theorem relabel_underlyingIso (hk : 2 ≤ k) (t : Nat) : UnderlyingIso (relabelG hk t) (relabelH hk t) :=
  glue_underlyingIso _ _ _ _

theorem card_relabelLabel (k t : Nat) : Fintype.card (EarLabel (SplitLabel k t)) = 6 * k * t + 4 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

open scoped Classical in
def UniformSplitCover (k t : Nat) : Prop :=
  ∃ s : (Fin t × Fin 3 × Fin (2 * k)) → SplitLabel k t → Prop,
    (∀ x, (splitG k t).CommonForest (splitH k t) (s x)) ∧
    ∀ e, ∑ x, (if s x e then 1 else 0 : Nat) = 2 * (3 * t + k - 1)

/-- The conclusions of manuscript Theorem 1 for the displayed pair. -/
structure SplitResult (k t : Nat) : Prop where
  labels : Fintype.card (SplitLabel k t) = 3 * k * t
  vertices : Fintype.card (SplitVertex k t) = 3 * t + k
  simpleG : (splitG k t).Simple
  simpleH : (splitH k t).Simple
  connectedG : (splitG k t).TwoConnected
  connectedH : (splitH k t).TwoConnected
  rightIsCompleteBipartite : ∀ u v, (splitH k t).Adj (fun _ => True) u v ↔
    (∃ r b, u = Sum.inl r ∧ v = Sum.inr b) ∨ (∃ r b, v = Sum.inl r ∧ u = Sum.inr b)
  commonInteger : (splitG k t).ExactColouring (splitH k t) (k + 1)
  individualG : (splitG k t).ExactColouring (splitG k t) k
  individualH : (splitH k t).ExactColouring (splitH k t) k
  commonFractional : FractionalExact (splitG k t) (splitH k t) (splitValue k t)

/-- The conclusions of manuscript Theorem 2 for the displayed relabellings. -/
structure RelabelResult {k : Nat} (hk : 2 ≤ k) (t : Nat) : Prop where
  labels : Fintype.card (EarLabel (SplitLabel k t)) = 6 * k * t + 4
  simpleG : (relabelG hk t).Simple
  simpleH : (relabelH hk t).Simple
  connectedG : (relabelG hk t).TwoConnected
  connectedH : (relabelH hk t).TwoConnected
  isomorphic : UnderlyingIso (relabelG hk t) (relabelH hk t)
  commonInteger : (relabelG hk t).ExactColouring (relabelH hk t) (k + 1)
  individualG : (relabelG hk t).ExactColouring (relabelG hk t) k
  individualH : (relabelH hk t).ExactColouring (relabelH hk t) k
  commonFractional : FractionalExact (relabelG hk t) (relabelH hk t) (splitValue k t)

theorem split_result_of_uniform (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t)
    (hu : UniformSplitCover k t) : SplitResult k t where
  labels := card_splitLabel k t
  vertices := by simp [Fintype.card_sum, Fintype.card_prod, Nat.add_comm, Nat.mul_comm]
  simpleG := splitG_simple k t
  simpleH := splitH_simple k t
  connectedG := splitG_twoConnected hk (threshold_blocks hk ht)
  connectedH := splitH_twoConnected hk (show 1 ≤ t from (by decide : 1 ≤ 2).trans (threshold_blocks hk ht))
  rightIsCompleteBipartite := splitH_bipartite k t
  commonInteger := split_exactColouring hk ht
  individualG := split_individual_exact hk ht _ (splitG_individual_upper hk t)
  individualH := split_individual_exact hk ht _ (splitH_individual_upper k t)
  commonFractional := split_fractionalExact_of_uniform hk hu

theorem relabel_result_of_uniform (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t)
    (hu : UniformSplitCover k t) : RelabelResult hk t where
  labels := card_relabelLabel k t
  simpleG := (relabel_simple hk t).1
  simpleH := (relabel_simple hk t).2
  connectedG := (relabel_twoConnected hk ht).1
  connectedH := (relabel_twoConnected hk ht).2
  isomorphic := relabel_underlyingIso hk t
  commonInteger := relabel_exactColouring hk ht
  individualG := (relabel_individual_exact hk ht).1
  individualH := (relabel_individual_exact hk ht).2
  commonFractional := glue_fractionalExact _ (splitValue_ge_four_thirds hk ht) (split_fractionalExact_of_uniform hk hu)

end Journal.Forests
