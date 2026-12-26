import Journal
open Filter Journal.Gaussian
open scoped Topology ComplexOrder
example : GaussianTrichotomyFixedFiveTarget := gaussianTrichotomyFixedFive
example : GaussianTrichotomyTarget := gaussianTrichotomy
example : ∀ d : ℕ, 1 ≤ d → ∀ σ : ℝ, 1 / 2 < σ → ClassicalFirstGainTarget d σ :=
  classicalFirstGain
example : ∀ σ : ℝ, 1 / 2 < σ →
  Tendsto (normalizedGain (fun t => (affineValue 2 σ t).toReal)
    (fun t => (quantumValue 2 σ t).toReal)
    (firstGainScale (gaussianScalarMaximum σ) σ))
    cheapLimit (𝓝 (sphericalCodeNumber 2 (signalRadius σ) : ℝ)) :=
  planarQuantumFirstGain
#print axioms gaussianTrichotomyFixedFive
#print axioms gaussianTrichotomy
#print axioms classicalFirstGain
#print axioms planarQuantumFirstGain
example : ∃ s > (1 : ℝ)/2, ∀ σ > s, sphericalCodeNumber 4 (signalRadius σ) = 24 :=
  physical_sphericalCodeNumber_four
#print axioms kissing_number_four
#print axioms fixedFive_realised_gain
#print axioms fixedFive_beats_code
example : ∃ s > (1 : ℝ)/2, ∀ σ > s, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
  normalDensityValue 4 σ t < randomizedValue 4 σ t := strict_advantage_values
example : ∃ ρ : QuantumMatrix 5, ρ.PosDef ∧ ∃ s > (1 : ℝ) / 2, ∀ σ > s,
  ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
    ∃ p : FiniteQuantumPolicy 4 5, p.rho = ρ ∧ FiniteActionMoments σ p.toNonSignaling ∧
      normalDensityValue 4 σ t ≤ policyCost σ t p.toNonSignaling ∧
      policyCost σ t p.toNonSignaling < randomizedValue 4 σ t := fixedFive_strict_advantage
#print axioms strict_advantage_values
#print axioms fixedFive_strict_advantage
example : ∀ d : ℕ, ∀ σ t, 0 ≤ t → normalDensityValue d σ t = quantumValue d σ t :=
  unrestrictedQuantumValue_eq
example : ∀ d : ℕ, ∀ σ t, randomizedValue d σ t = deterministicValue d σ t :=
  randomizedValue_eq
example (k : ℕ) {σ : ℝ} (hσ : 1/2 < σ) :
    ∃ p : Journal.Lenses.General.StrictCapData k (Real.arcsin (1 / signalRadius σ)),
      GainUpper cheapLimit (relativeGain (k + 3) σ (quantumValue (k + 3) σ)) (capRatio p) :=
  quantumGainUpper k hσ
#print axioms quantumGainUpper
open Journal.CapPacking Journal.GeneralSteering Journal.GeneralRate
example (d : ℕ) (hd : 2 ≤ d) {σ : ℝ} (hs : 1/2 < σ) :
    GainLower cheapLimit (relativeGain d σ (nonsignalingValue d σ))
      (1 / f_d d hd (signalRadius σ)) := nonsignalingGainLower d hd hs
example {d n N : ℕ} (D : SteeringData n N) (e : Fin N → Signal d) {σ : ℝ}
    (hs : 1 / 2 < σ) (he : ∀ i, ‖e i‖ = 1) (hi : Function.Injective e)
    (hc : CloseOrthogonal D e σ) (hw : ∀ i, 0 < activationWeight D i) :
    ((∑ i, activationWeight D i ^ (signalRadius σ - 1) /
        offerWeight D i ^ (signalRadius σ - 2) : ℝ) : EReal) ≤
      Filter.liminf (fun t => (relativeGain d σ (normalDensityValue d σ) t : EReal)) cheapLimit :=
  Journal.SteeringGain.normal_quantum_gain_liminf D e hs he hi hc hw
#print axioms Journal.SteeringGain.normal_quantum_gain_liminf
#print axioms nonsignalingGainLower
example {a : ℝ} (ha : 1 < a) :
    sphericalCodeNumber 2 a = ⌊Real.pi / Real.arcsin (1 / a)⌋₊ := planarCodeNumber ha
open scoped ENNReal
example {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      randomizedValue d σ t < (d : ℝ≥0∞) * randomizedValue 1 σ t :=
  Journal.AxisGain.randomizedValue_lt_mul_one hd hσ

section Matroids
open Journal.Weights
variable {K E J G : Type*} [Field K] [Finite J] [Finite E] [AddCommGroup G]

example [CharZero K] (A : Matrix J E K) (W : E → Set G)
    (hf : ∀ e, (W e).Finite) (hn : ∀ e, (W e).Nonempty) :
    let S := matrixBasisSums A.col W
    let H := periods S
    (Nat.card H : ℤ) * (1 - (columnRank A.col : ℤ) +
      (matrixFibreRankSum A.col (projectedLists (periodQuotient S) W) : ℤ)) ≤ (S.ncard : ℤ) :=
  (matrixWeightBound_iff _ _).mp (schrijverSeymour_matrix_charZero A W hf hn)

example {p : ℕ} (hp : 0 < p) [CharP K p] (A : Matrix J E K) (W : E → Set G)
    (hf : ∀ e, (W e).Finite) (hn : ∀ e, (W e).Nonempty)
    (ht : 0 < columnRank A.col → matrixTame p A.col W) :
    matrixWeightBound A.col W :=
  schrijverSeymour_matrix_tame_charP hp A W hf hn ht
#print axioms schrijverSeymour_matrix_charZero
#print axioms schrijverSeymour_matrix_tame_charP
end Matroids

section Graphs
open Journal.Forests
example {k t : ℕ} (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    RelabelResult hk t := commonForestCover hk ht
example {k t : ℕ} (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    (relabelG hk t).ExactColouring (relabelH hk t) (k+1) ∧
    FractionalExact (relabelG hk t) (relabelH hk t) (splitValue k t) ∧
    splitValue k t + 1 < ((k + 1 : ℕ) : ℝ) := commonForestGap hk ht
example : Tendsto (fun k : ℕ => splitGap k (splitMinimumT k)) atTop (𝓝 ((11 : ℝ) / 9)) :=
  splitGap_minimum_tendsto
#print axioms commonForestCover
#print axioms commonForestGap
#print axioms uniform_spanning_trees
#print axioms splitGap_minimum_tendsto
end Graphs

example :
    ∃ D : BipartiteAmplitude 5 5, D.rank = 5 ∧
      ∃ hD : ‖amplitudeTensorKet D‖ = 1, ∃ σ₀ > (1 : ℝ) / 2,
        ∀ σ > σ₀, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
          nonsignalingValue 4 σ t < normalDensityValue 4 σ t ∧
            ∃ p : FiniteQuantumPolicy 4 5,
              HEq p.toNormalTensorPolicy.state (amplitudePureTensorState D hD) ∧
              FiniteActionMoments σ p.toNormalTensorPolicy.toNonSignaling ∧
              normalDensityValue 4 σ t ≤ policyCost σ t p.toNormalTensorPolicy.toNonSignaling ∧
              policyCost σ t p.toNormalTensorPolicy.toNonSignaling < randomizedValue 4 σ t :=
  gaussianTrichotomyFixedPureFive
example :
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
      nonsignalingValue 4 σ t < normalDensityValue 4 σ t ∧
      normalDensityValue 4 σ t < randomizedValue 4 σ t := gaussianPhysicalTrichotomy
#print axioms gaussianTrichotomyFixedPureFive
#print axioms gaussianPhysicalTrichotomy

example (k : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ p : Journal.Lenses.General.StrictCapData k (Real.arcsin (1 / signalRadius σ)),
      GainUpper cheapLimit (relativeGain (k + 3) σ (quantumValue (k + 3) σ)) (capRatio p) ∧
      capRatio p < 1 / f_d (k + 3) (by omega) (signalRadius σ) ∧
      GainLower cheapLimit (relativeGain (k + 3) σ (nonsignalingValue (k + 3) σ))
        (1 / f_d (k + 3) (by omega) (signalRadius σ)) ∧
      ∀ᶠ t in cheapLimit, nonsignalingValue (k + 3) σ t < quantumValue (k + 3) σ t :=
  Journal.HigherNS.theorem2_higher_nonsignaling k hσ
#print axioms Journal.HigherNS.theorem2_higher_nonsignaling
example {σ : ℝ} (hσ : 1 / 2 < σ)
    (hnon : Real.pi / Real.arcsin (1 / signalRadius σ) ≠
      (⌊Real.pi / Real.arcsin (1 / signalRadius σ)⌋₊ : ℝ)) :
    ∀ᶠ t in cheapLimit, nonsignalingValue 2 σ t < quantumValue 2 σ t :=
  Journal.PlanarNS.eventually_nonsignalingValue_lt_quantumValue hσ hnon
#print axioms Journal.PlanarNS.eventually_nonsignalingValue_lt_quantumValue

/- No moment condition is placed on the three input policy classes. -/
example :
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
      (⨅ p : NonSignalingPolicy 4, policyCost σ t p) <
        (⨅ p : NormalDensityPolicy 4, policyCost σ t p.toNonSignaling) ∧
      (⨅ p : NormalDensityPolicy 4, policyCost σ t p.toNonSignaling) <
        (⨅ p : RandomizedPolicy 4, policyCost σ t p.toNonSignaling) :=
  Journal.AllPolicies.gaussianPhysicalTrichotomy_allPolicies
#print axioms Journal.AllPolicies.gaussianPhysicalTrichotomy_allPolicies

section GeneralRelabel
open Journal.Forests Journal.Forests.LabelledGraph
variable {V W E : Type} {G : LabelledGraph V E} {H : LabelledGraph W E}
example [Fintype V] [Fintype W] [Fintype E] (L : Nat) (hl : 1 ≤ L)
    (hG : G.Simple) (hH : H.Simple) (hGc : G.TwoConnected) (hHc : H.TwoConnected)
    {c : Nat} {β : ℝ} (hc : G.ExactColouring H c) (hf : FractionalExact G H β)
    (hβ₁ : 1 < β) (hβ : (2 * (L : ℝ)) / (2 * (L : ℝ) - 1) ≤ β) :
    ∃ (V₁ V₂ A : Type) (_ : Fintype V₁) (_ : Fintype V₂) (_ : Fintype A)
      (G₁ : LabelledGraph V₁ A) (G₂ : LabelledGraph V₂ A),
      Fintype.card A = 2 * Fintype.card E + 2 * L ∧ G₁.Simple ∧ G₂.Simple ∧
      G₁.TwoConnected ∧ G₂.TwoConnected ∧ UnderlyingIso G₁ G₂ ∧
      G₁.ExactColouring G₂ c ∧ FractionalExact G₁ G₂ β :=
  Journal.ExtendEars.lemma6 L hl hG hH hGc hHc hc hf hβ₁ hβ
#print axioms Journal.ExtendEars.lemma6
end GeneralRelabel

