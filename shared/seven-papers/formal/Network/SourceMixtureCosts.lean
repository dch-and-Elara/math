import Network.SourceMixture
import Network.SourceProgressions
import Network.SourceSplitRegion

namespace Network.Source
open MeasureTheory Set

noncomputable def mixedLaw (a p l u : ℝ) : Measure ℝ :=
  mix p (Cantor.fairLaw (Cantor.ratio a)) (intervalUniform l u)

/-- 607 Theorem 4(3). Exact and robust costs refer to the same mixture,
    with an arbitrary nondegenerate interval separated from the Cantor. -/
theorem mixture_costs (q : ℕ) {a p l u : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hp : 0 < p) (hp' : p < 1) (hlu : l < u)
    (hd : Disjoint (Cantor.carrier (Cantor.ratio a)) (Icc l u)) :
    let μ := mixedLaw a p l u
    let S := fanoIndex q
    let G := indexDAG S
    IsProbabilityMeasure μ ∧ μ.support = Cantor.carrier (Cantor.ratio a) ∪ Icc l u ∧
    IsCompact μ.support ∧ assouadDim μ.support = 1 ∧
    (∀ c ∈ symmetricCosts S (ExactRegion G μ.support), ((58:ℝ)/19)^q ≤ c) ∧
    p*7^q + (1-p)*a*3^q ∈ symmetricCosts S (RobustRegion G μ) := by
  let A := Cantor.carrier (Cantor.ratio a)
  let μ := mixedLaw a p l u
  obtain ⟨hA,hν,hν',_,he,_⟩ := Cantor.fair_regions (indexDAG (fanoIndex q)) ha ha'
  obtain ⟨hτ,hτ'⟩ := interval_spec hlu
  obtain ⟨hm,hs,h0,h1⟩ := mix_spec hν' hτ' hd hp hp'
  change IsProbabilityMeasure μ at hm
  have hc : IsCompact μ.support := hs.symm ▸ (hA.union isCompact_Icc)
  have hi : Icc l u ⊆ μ.support := by rw [show μ.support = _ from hs]; exact subset_union_right
  have hfull := interval_full hlu hi
  have hn : A.Nonempty := Set.range_nonempty _
  obtain ⟨γ,H⟩ := separated_split hA isCompact_Icc hn (nonempty_Icc.mpr hlu.le) hd
  have hm' : μ (A ∪ Icc l u)ᶜ = 0 := by
    rw [← show μ.support = A ∪ Icc l u from hs]
    exact μ.measure_compl_support
  have hu := split_fano q H (hA.union isCompact_Icc) hm' hA he ha ha'
  refine ⟨hm,hs,hc,hfull,fun _ hz => fano_exact_full q
    ((nonempty_Icc.mpr hlu.le).mono hi) hc hfull hz,?_⟩
  change atomMass μ (membershipBit A) 0 = _ at h0
  change atomMass μ (membershipBit A) 1 = _ at h1
  rw [h0,h1] at hu
  rw [show p*7^q + (1-p)*a*3^q = (1-p)*(a*3^q) + (7:ℝ)^q*p by ring]
  exact hu

theorem mixture_gap (q : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let S := fanoIndex q
    let G := indexDAG S
    ∃ p c : ℝ, 0 < p ∧ p < 1 ∧ 0 < c ∧
      c ∈ symmetricCosts S (RobustRegion G (mixedLaw a p 2 3)) ∧
      ∀ b ∈ symmetricCosts S (ExactRegion G (mixedLaw a p 2 3).support),
        ((58:ℝ)/57)^q / 2 ≤ b/c := by
  let p := ((3:ℝ)/7)^q / 2
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := by
    unfold p
    linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/7) (by norm_num) (n := q)]
  have hd : Disjoint (Cantor.carrier (Cantor.ratio a)) (Icc (2:ℝ) 3) := by
    obtain ⟨hr,hr',_⟩ := Cantor.ratio_spec ha ha'
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ hx
    linarith [(Cantor.point_bounds hr (by linarith) x).2,hx.1]
  obtain ⟨_,_,_,_,he,hu⟩ := mixture_costs q ha ha' hp hp' (by norm_num) hd
  let c := p*7^q + (1-p)*a*3^q
  have hc : 0 < c := by unfold c; have := sub_pos.mpr hp'; positivity
  refine ⟨p,c,hp,hp',hc,hu,fun b hb => (le_div_iff₀ hc).mpr ?_⟩
  have hle : c ≤ 2 * 3^q := by
    have heq : p*7^q = 3^q/2 := by unfold p; rw [div_pow]; field_simp
    have hlt : (1-p)*a ≤ 1 := by nlinarith
    unfold c
    rw [heq]
    linarith [mul_le_mul_of_nonneg_right hlt (by positivity : (0:ℝ) ≤ 3^q)]
  refine (mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ (58/57)^q/2)).trans
    (le_trans (le_of_eq ?_) (he b hb))
  rw [show (58/57:ℝ)^q / 2 * (2 * 3^q) = (58/57:ℝ)^q * 3^q by ring,← mul_pow]
  norm_num

#print axioms Network.Source.mixture_costs
#print axioms Network.Source.mixture_gap
end Network.Source
