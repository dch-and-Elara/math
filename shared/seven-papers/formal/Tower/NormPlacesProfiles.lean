import Tower.NormPlacesOutside
import Tower.NormPlacesOldRows

open NumberField
namespace Seven.Tower.Curves
open Seven.Tower.Norm Seven.Tower.Primes Seven.Tower.Jacobian
open Seven.Tower.SignAction Seven.Tower.Uniform Finset
noncomputable section
attribute [local instance] Primes.Data.normNumberField
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- The global constructions may enlarge the requested set, for example
to include the remaining factors in the isogeny formula. -/
def StageAt (D : Data) : Prop :=
  ∀ (n : ℕ) (d : ℚ), d ≠ 0 →
    ∀ T : Finset (FinitePlace (D.K n)), ∃ S : Stage D n d, T ⊆ S.H.support.finite

def StageProvider : Prop := ∀ D : Data, StageAt D

namespace Stage
variable {D : Data} {n : ℕ} {d : ℚ} (S : Stage D n d)

theorem local_infinite {v : S.V} {w : InfinitePlace (D.K n)}
    (label : S.H.support.label v = .inl w) : S.H.step.places v = infiniteLocal D n d w := by
  change (actual D n d).completion (D.stepSign n) (S.H.site v) = _
  rw [S.site v,label]
  rfl

theorem local_finite {v : S.V} {w : ↥S.H.support.finite}
    (label : S.H.support.label v = .inr w) : S.H.step.places v = finiteLocal D n d w.val := by
  change (actual D n d).completion (D.stepSign n) (S.H.site v) = _
  rw [S.site v,label]
  rfl

theorem over_infinite {v : S.V} {w : InfinitePlace (D.K n)} (p : ℕ)
    (label : S.H.support.label v = .inl w) : S.H.step.over v p ↔ p = 0 := by
  have lab : S.H.step.support.label v = .inl w := label
  simp [Step.over,lab]

theorem over_finite {v : S.V} {w : ↥S.H.support.finite} (p : ℕ)
    (label : S.H.support.label v = .inr w) : S.H.step.over v p ↔ overPrime w.val p := by
  have lab : S.H.step.support.label v = .inr w := label
  simp [Step.over,lab,overPrime]

end Stage

section
variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
  {B : FieldInputs N} (F : PrimeFamily B) (matchC : ConductorMatches F)
  (C : FiniteCompletions F.D) (G : GoodReductionRules F.D C) (Q : QuarticRules F.D)
  (R : RationalKummerRules F.D)

include G Q R matchC in
theorem firstLocal_of_support (m : ℕ) (s : Finset ℕ) (b : Bool)
    (S : Stage F.D 0 (firstTwist F.D s b)) (support : normSupport F.D 0 m ⊆ S.H.support.finite) :
    FirstLocal S := by
  refine ⟨fun i hi w => support (first_in_support m i hi w),?_,?_⟩
  · intro v outside
    cases label : S.H.support.label v with
    | inl w => exact (outside 0 ((S.over_infinite 0 label).mpr rfl)).elim
    | inr w =>
      obtain ⟨p,hp,above⟩ := finite_prime w.val
      have hv := (S.over_finite p label).mpr above
      have no (i : Fin 6) (eq : p = Step.firstPrime i) : False := outside i (eq ▸ hv)
      have h2 : p ≠ 2 := no 1
      have h3 : p ≠ 3 := no 2
      have h11 : p ≠ 11 := no 3
      have h71 : p ≠ 71 := no 4
      have h79 : p ≠ 79 := no 5
      have bad : p ∉ oldBad := by simp only [oldBad,mem_insert,mem_singleton]; tauto
      rw [S.local_finite label]
      exact first_outside_finite F C G Q s b hp above bad h79
  · intro i v hi
    cases label : S.H.support.label v with
    | inl w =>
      have hp := (S.over_infinite _ label).mp hi
      rw [S.local_infinite label]
      fin_cases i <;> first | exact .inl (first_real_row F R s b w) | contradiction
    | inr w =>
      have hp := (S.over_finite _ label).mp hi
      rw [S.local_finite label]
      fin_cases i
      · obtain ⟨p,prime,above⟩ := finite_prime w.val
        have zero : p = 0 := S.H.step.over_unique ((S.over_finite p label).mpr above) hi
        exact (prime.ne_zero zero).elim
      · exact .inr ⟨rfl,first_split_at_finite C hp (.inl rfl)⟩
      · exact .inl (first_odd_row F C R matchC s b hp (.inl rfl))
      · exact .inr ⟨rfl,first_split_at_finite C hp (.inr (.inl rfl))⟩
      · exact .inl (first_odd_row F C R matchC s b hp (.inr (.inl rfl)))
      · exact .inl (first_odd_row F C R matchC s b hp (.inr (.inr rfl)))

include G Q R matchC in
theorem secondLocal_of_support (m : ℕ) (s : Finset ℕ)
    (S : Stage F.D 1 (packet F.D s)) (support : normSupport F.D 1 m ⊆ S.H.support.finite) :
    SecondLocal S := by
  refine ⟨fun w => support (second_in_support m _ (.inl rfl) _ w),
    fun w => support (second_in_support m _ (.inr rfl) _ w),?_,?_⟩
  · intro q v hv
    cases label : S.H.support.label v with
    | inl w =>
      have hp := (S.over_infinite _ label).mp hv
      cases q <;> contradiction
    | inr w =>
      have hp := (S.over_finite _ label).mp hv
      rw [S.local_finite label]
      cases q
      · exact second_row19 F C R matchC s hp
      · exact second_row85121 F C R s hp
  · intro v h19 h85
    cases label : S.H.support.label v with
    | inl w =>
      rw [S.local_infinite label]
      exact .inl (split_at_complex w (complex_from_first (by decide) w))
    | inr w =>
      obtain ⟨p,prime,above⟩ := finite_prime w.val
      have hv := (S.over_finite p label).mpr above
      rw [S.local_finite label]
      by_cases e : p = 2
      · subst p
        exact .inr (.inl ⟨hv,second_dyadic_row F C R matchC s above⟩)
      · exact .inl (second_outside_finite F C G Q s prime above e
          (fun eq => h19 (eq ▸ hv)) (fun eq => h85 (eq ▸ hv)))

include G Q matchC in
theorem higherLocal_of_support (m : ℕ) (j : ℕ) (hj : j < m) (s : Finset ℕ)
    (future : ∀ i ∈ s, j < i) (S : Stage F.D (j+2) (packet F.D s))
    (support : normSupport F.D (j+2) m ⊆ S.H.support.finite) : HigherLocal S := by
  refine ⟨fun w => support (pair_in_support hj (.inl rfl) _ w),
    fun w => support (pair_in_support hj (.inr rfl) _ w),?_,?_⟩
  · intro v hP hQ
    cases label : S.H.support.label v with
    | inl w =>
      rw [S.local_infinite label]
      exact split_at_complex w (complex_from_first (by omega) w)
    | inr w =>
      obtain ⟨p,hp,above⟩ := finite_prime w.val
      have hv := (S.over_finite p label).mpr above
      rw [S.local_finite label]
      exact higher_outside_finite F C G Q matchC j s future hp above
        ⟨fun eq => hP (eq ▸ hv),fun eq => hQ (eq ▸ hv)⟩
  · intro k hk _ v hv
    cases label : S.H.support.label v with
    | inl w => exact ((F.D.prime _ (F.D.ok k).1).ne_zero ((S.over_infinite _ label).mp hv)).elim
    | inr w =>
      rw [S.local_finite label]
      exact higher_fresh_finite F C G j s hk future ((S.over_finite _ label).mp hv)

include matchC G Q R in
theorem places_from_stage (stage : StageAt F.D) (m : ℕ) : Places F.D m where
  first := by
    intro s _ b
    obtain ⟨S,h⟩ := stage 0 (firstTwist F.D s b) (first_ne s b) (normSupport F.D 0 m)
    exact ⟨S,firstLocal_of_support F matchC C G Q R m s b S h⟩
  second := by
    intro s _
    obtain ⟨S,h⟩ := stage 1 (packet F.D s) (packet_ne F.D s) (normSupport F.D 1 m)
    exact ⟨S,secondLocal_of_support F matchC C G Q R m s S h⟩
  higher := by
    intro j hj s _ future
    obtain ⟨S,h⟩ := stage (j+2) (packet F.D s) (packet_ne F.D s) (normSupport F.D (j+2) m)
    exact ⟨S,higherLocal_of_support F matchC C G Q m j hj s future S h⟩

include matchC G Q R in
theorem places_from_local_rules (stage : StageProvider) (m : ℕ) : Places F.D m :=
  places_from_stage F matchC C G Q R (stage F.D) m

end

theorem FullPrimeFamily.places {B : FixedField.Built} (F : FullPrimeFamily B)
    (C : FiniteCompletions F.family.D) (G : GoodReductionRules F.family.D C) (Q : QuarticRules F.family.D)
    (R : RationalKummerRules F.family.D) (stage : StageProvider) (m : ℕ) : Places F.family.D m :=
  places_from_local_rules F.family F.residues C G Q R stage m

end
#print axioms firstLocal_of_support
#print axioms secondLocal_of_support
#print axioms higherLocal_of_support
#print axioms places_from_stage
#print axioms places_from_local_rules
#print axioms FullPrimeFamily.places
end Seven.Tower.Curves
