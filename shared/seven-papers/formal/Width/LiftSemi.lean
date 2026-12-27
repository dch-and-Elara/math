import Width.Lift
import ThetaGauge.Semialgebraic

open Set MvPolynomial
open scoped Matrix BigOperators

namespace Width

variable {K : Type} {J : K → Type} [DecidableEq K] [Fintype K] [Nonempty K]
    [∀ k, Fintype (J k)]

private abbrev WitnessCoords (g : K) := ThetaGauge.Coordinates (J g)

private noncomputable def liftedDot (g : K) (i j : Option (J g)) :
    MvPolynomial (Sigma J ⊕ WitnessCoords (J := J) g) ℝ :=
  ∑ k : Fin (Fintype.card (Option (J g))), X (.inr (i,k)) * X (.inr (j,k))

@[simp] private theorem eval_liftedDot (g : K) (z : (Sigma J ⊕ WitnessCoords (J := J) g) → ℝ)
    (i j : Option (J g)) :
    eval z (liftedDot g i j) = ThetaGauge.row (fun k => z (.inr k)) i ⬝ᵥ
      ThetaGauge.row (fun k => z (.inr k)) j := by
  simp [liftedDot, ThetaGauge.row, dotProduct]

private noncomputable def liftedScore (g : K) :
    MvPolynomial (Sigma J ⊕ WitnessCoords (J := J) g) ℝ :=
  ∑ i : J g, X (.inl ⟨g,i⟩) * liftedDot g none (some i)^2

@[simp] private theorem eval_liftedScore (g : K) (z : (Sigma J ⊕ WitnessCoords (J := J) g) → ℝ) :
    eval z (liftedScore g) =
      ThetaGauge.score (fun i => z (.inl ⟨g,i⟩)) (fun k => z (.inr k)) := by
  simp [liftedScore, ThetaGauge.score]

private theorem liftedWitness_test (g : K) (Q : J g → J g → Prop) :
    ThetaGauge.IsSemialgebraic
      {z : (Sigma J ⊕ WitnessCoords (J := J) g) → ℝ | (fun k => z (.inr k)) ∈ ThetaGauge.witnessSpace Q} := by
  classical
  rw [show {z : (Sigma J ⊕ WitnessCoords (J := J) g) → ℝ | (fun k => z (.inr k)) ∈ ThetaGauge.witnessSpace Q} =
      (⋂ i : Option (J g), {z | eval z (liftedDot g i i - 1) = 0}) ∩
        ⋂ e : {e : J g × J g // Q e.1 e.2},
          {z | eval z (liftedDot g (some e.val.1) (some e.val.2)) = 0} from ?_]
  · exact (ThetaGauge.IsSemialgebraic.iInter fun _ => ThetaGauge.IsSemialgebraic.zero _).inter
      (ThetaGauge.IsSemialgebraic.iInter fun _ => ThetaGauge.IsSemialgebraic.zero _)
  · ext z
    simp only [ThetaGauge.witnessSpace, mem_ofPred_eq, mem_iInter, mem_inter_iff,
      map_sub, map_one, sub_eq_zero, eval_liftedDot]
    exact and_congr_right fun _ => ⟨fun ho e => ho _ _ e.property,fun ho i j hij => ho ⟨(i,j),hij⟩⟩

private theorem exceeds_test (ts : ThetaGauge.TarskiSeidenberg.{0}) (g : K) (Q : J g → J g → Prop) :
    ThetaGauge.IsSemialgebraic {x | ∃ u ∈ ThetaGauge.witnessSpace Q,
      1 < ThetaGauge.score (getBlock g x) u} := by
  have h := ts _ ((liftedWitness_test g Q).inter (ThetaGauge.IsSemialgebraic.pos (liftedScore g - 1)))
  convert h using 1
  ext x
  simp [ThetaGauge.project, sub_pos]
  rfl

private theorem attained_test (ts : ThetaGauge.TarskiSeidenberg.{0}) (g : K) (Q : J g → J g → Prop) :
    ThetaGauge.IsSemialgebraic {x | ∃ u ∈ ThetaGauge.witnessSpace Q,
      ThetaGauge.score (getBlock g x) u = 1} := by
  have h := ts _ ((liftedWitness_test g Q).inter (ThetaGauge.IsSemialgebraic.zero (liftedScore g - 1)))
  convert h using 1
  ext x
  simp [ThetaGauge.project, sub_eq_zero]
  rfl

theorem liftedGauge_unit_semialgebraic (ts : ThetaGauge.TarskiSeidenberg.{0})
    (Q : ∀ k, J k → J k → Prop) (hq : ∀ k i j, Q k i j → i ≠ j) :
    ThetaGauge.IsSemialgebraic (liftedGauge Q hq).unit := by
  classical
  let N : ∀ k, (J k → ℝ) → ℝ := fun k => ThetaGauge.W (Q k)
  let ex (k) : Set (Sigma J → ℝ) := {x | ∃ u ∈ ThetaGauge.witnessSpace (Q k),
      1 < ThetaGauge.score (getBlock k x) u}
  let att (k) : Set (Sigma J → ℝ) := {x | ∃ u ∈ ThetaGauge.witnessSpace (Q k),
      ThetaGauge.score (getBlock k x) u = 1}
  let cone : Set (Sigma J → ℝ) := {x | ∀ i, 0 ≤ x i}
  have hcone : ThetaGauge.IsSemialgebraic cone := by
    rw [show cone = ⋂ i, {x | 0 ≤ x i} by ext x; simp [cone]]
    exact ThetaGauge.IsSemialgebraic.iInter (fun i => by
      simpa only [eval_X] using ThetaGauge.IsSemialgebraic.nonneg (X i))
  have hex : ThetaGauge.IsSemialgebraic (⋂ k, (ex k)ᶜ) :=
    ThetaGauge.IsSemialgebraic.iInter (fun k => (exceeds_test ts k (Q k)).compl)
  have hat : ThetaGauge.IsSemialgebraic (⋂ k, (att k)ᶜ)ᶜ :=
    (ThetaGauge.IsSemialgebraic.iInter (fun k => (attained_test ts k (Q k)).compl)).compl
  have he : (liftedGauge Q hq).unit = cone ∩ (⋂ k, (ex k)ᶜ) ∩ (⋂ k, (att k)ᶜ)ᶜ := by
    ext x
    simp only [ConeGauge.unit, liftedGauge, cone, ex, att, mem_inter_iff, mem_iInter,
      mem_compl_iff, mem_ofPred_eq, not_forall, not_not]
    have hbound (hx : ∀ i, 0 ≤ x i) (k : K) :
        IsGreatest ((ThetaGauge.score (getBlock k x)) '' ThetaGauge.witnessSpace (Q k))
          (N k (getBlock k x)) := by
      change IsGreatest _ (ThetaGauge.W (Q k) (getBlock k x))
      rw [ThetaGauge.W_of_nonneg _ (x := getBlock k x) (fun i => hx ⟨k,i⟩), ← ThetaGauge.thetaValues_eq_image]
      exact ThetaGauge.weightedTheta_isGreatest _ (hq k) _
    constructor
    · rintro ⟨hx,hV⟩
      have hmax (k : K) : N k (getBlock k x) ≤ 1 := hV ▸ le_maxGauge N x k
      obtain ⟨k,hk,heq⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
        (fun k => N k (getBlock k x))
      have hh : N k (getBlock k x) = 1 := heq.symm.trans hV
      refine ⟨⟨hx,fun k ⟨u,hu,hu'⟩ => hu'.not_ge (((hbound hx k).2 ⟨u,hu,rfl⟩).trans (hmax k))⟩, k,?_⟩
      obtain ⟨u,hu,he⟩ := (hbound hx k).1
      exact ⟨u,hu,he.trans hh⟩
    · rintro ⟨⟨hx,hno⟩, k,u,hu,he⟩
      refine ⟨hx,le_antisymm ((maxGauge_le_iff N x 1).mpr ?_) ?_⟩
      · intro j
        obtain ⟨v,hv,hval⟩ := (hbound hx j).1
        exact le_of_not_gt (fun hh => hno j ⟨v,hv,hval ▸ hh⟩)
      · calc
          1 = ThetaGauge.score (getBlock k x) u := he.symm
          _ ≤ N k (getBlock k x) := (hbound hx k).2 ⟨u,hu,rfl⟩
          _ ≤ _ := le_maxGauge N x k
  rw [he]
  exact (hcone.inter hex).inter hat

end Width




