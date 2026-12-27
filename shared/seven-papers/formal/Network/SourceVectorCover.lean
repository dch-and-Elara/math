import Network.Subcritical

namespace Network.VectorSource
open Set
variable {m : ℕ}

def AssouadCover (K : Set (Block m)) (u : ℝ) : Prop :=
  ∃ A > (0 : ℝ), ∀ x ∈ K, ∀ R r : ℝ, 0 < r → r < R →
    ∃ centers : Finset (Block m), (centers.card : ℝ) ≤ A * (R / r) ^ u ∧
      ∀ z ∈ K ∩ Metric.closedBall x R, ∃ c ∈ centers, dist z c ≤ r

noncomputable def assouadDim (K : Set (Block m)) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ AssouadCover K u}

theorem ambient_cover (K : Set (Block m)) : AssouadCover K m := by
  classical
  refine ⟨(5:ℝ)^m,by positivity,fun x _ R r hr hR => ?_⟩
  let k := ⌈R/r⌉₊
  let make (a : Fin m → Fin (2*k+1)) : Block m := fun i => gridValue (x i) r (a i)
  let T := Finset.univ.image make
  have hR₀ : 0 ≤ R/r := div_nonneg (hr.le.trans hR.le) hr.le
  have hlarge : 1 ≤ R/r := (le_div_iff₀ hr).mpr (by simpa using hR.le)
  have hk : R ≤ r*k := by
    rw [mul_comm r]
    exact (div_le_iff₀ hr).mp (Nat.le_ceil _)
  refine ⟨T,?_,fun z hz => ?_⟩
  · have hcard : T.card ≤ (2*k+1)^m := by
      simpa using Finset.card_image_le (s := Finset.univ) (f := make)
    have hcast : (T.card:ℝ) ≤ (2*(k:ℝ)+1)^m := by exact_mod_cast hcard
    rw [Real.rpow_natCast,← mul_pow]
    exact hcast.trans (pow_le_pow_left₀ (by positivity)
      (by unfold k; linarith [Nat.ceil_lt_add_one hR₀]) _)
  · let a (i : Fin m) := gridLabel k (x i) r (z i)
    refine ⟨make a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,?_⟩
    apply (dist_pi_le_iff hr.le).mpr
    intro i
    have hzc : dist (z i) (x i) ≤ r*k := (dist_le_pi_dist _ _ i).trans
      ((show dist z x ≤ R from hz.2).trans hk)
    unfold make a
    rw [gridLabel_value _ _ _ hr hzc,dist_comm]
    exact gridRound_error _ _ hr

theorem assouad_cover_above {K : Set (Block m)} {u : ℝ} (hu : assouadDim K < u) :
    0 ≤ u ∧ AssouadCover K u := by
  have hb : BddBelow {v : ℝ | 0 ≤ v ∧ AssouadCover K v} := ⟨0, fun _ hv => hv.1⟩
  have hn : ({v : ℝ | 0 ≤ v ∧ AssouadCover K v} : Set ℝ).Nonempty :=
    ⟨m, Nat.cast_nonneg _, ambient_cover K⟩
  obtain ⟨v, hv, hvu⟩ := (csInf_lt_iff hb hn).mp hu
  obtain ⟨A, hA, hcov⟩ := hv.2
  refine ⟨hv.1.trans hvu.le, ⟨A, hA, fun x hx R r hr hR => ?_⟩⟩
  obtain ⟨T, hcard, hT⟩ := hcov x hx R r hr hR
  have hlarge : 1 ≤ R/r := (le_div_iff₀ hr).mpr (by simpa using hR.le)
  exact ⟨T, hcard.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hlarge hvu.le) hA.le), hT⟩

private theorem exists_separated_cover {S : Set (Block m)} (hS : IsCompact S) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset (Block m), (↑T : Set (Block m)) ⊆ S ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → r < dist a b) ∧
      ∀ z ∈ S, ∃ a ∈ T, dist z a ≤ r := by
  let e : NNReal := ⟨r, hr.le⟩
  have he : 0 < e := hr
  obtain ⟨U, _, hUfinite, hUcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact (ε := e/2) (by positivity) hS
  have hpacking : Metric.packingNumber e S ≠ ⊤ := by
    have h := Metric.packingNumber_two_mul_le_externalCoveringNumber (e/2) S
    rw [show 2*(e/2) = e by ring] at h
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hUfinite)
      (h.trans hUcover.externalCoveringNumber_le_encard)
  let P := Metric.maximalSeparatedSet e S
  have hPfinite : P.Finite :=
    Set.encard_ne_top_iff.mp ((Metric.encard_maximalSeparatedSet hpacking).trans_ne hpacking)
  have hPcover := Metric.isCover_maximalSeparatedSet hpacking
  refine ⟨hPfinite.toFinset, by simpa using (Metric.maximalSeparatedSet_subset (ε := e) (A := S)),
    ?_, ?_⟩
  · intro a ha b hb hab
    have hs := Metric.isSeparated_maximalSeparatedSet (ε := e) (A := S)
      (by simpa using ha) (by simpa using hb) hab
    change (↑e : ENNReal) < edist a b at hs
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hs
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hs
  · intro z hz
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp
      ((Metric.isCover_iff_subset_iUnion_closedBall.mp hPcover) hz)
    exact ⟨a, by simpa using ha, hza⟩

/-- Below the Assouad dimension there are separated alphabets with arbitrarily
    large scale ratio and at least the stated power of that ratio in symbols. -/
theorem assouad_large_packing {K : Set (Block m)} (hK : IsCompact K) {u : ℝ}
    (hu₀ : 0 ≤ u) (hu : u < assouadDim K) (B : ℝ) (hB : 1 ≤ B) :
    ∃ x ∈ K, ∃ R r : ℝ, 0 < r ∧ r < R ∧ B ≤ R/r ∧
      ∃ T : Finset (Block m), (↑T : Set (Block m)) ⊆ K ∩ Metric.closedBall x R ∧
        ((R/r)^u ≤ T.card) ∧ (∀ a ∈ T, ∀ b ∈ T, a ≠ b → r < dist a b) := by
  by_contra! hn
  have hall : AssouadCover K u := by
    refine ⟨(B+1)^u, Real.rpow_pos_of_pos (by linarith) _, fun x hx R r hr hR => ?_⟩
    let R' := R+B*r
    have hR' : r < R' := hR.trans_le (by dsimp [R']; nlinarith)
    have hb : B ≤ R'/r := (le_div_iff₀ hr).mpr (by dsimp [R']; linarith)
    have hc : IsCompact (K ∩ Metric.closedBall x R') :=
      hK.inter_right Metric.isClosed_closedBall
    obtain ⟨T, ht, hsep, hcov⟩ := exists_separated_cover hc hr
    have ht' := hn x hx R' r hr hR' hb T ht
    have hcard : (T.card : ℝ) < (R'/r)^u := by
      apply lt_of_not_ge
      intro h
      obtain ⟨a, ha, b, hb', hab, hdist⟩ := ht' h
      exact (not_lt_of_ge hdist) (hsep a ha b hb' hab)
    have hlarge : 1 ≤ R/r := (le_div_iff₀ hr).mpr (by simpa using hR.le)
    have hcmp : R'/r ≤ (B+1)*(R/r) := by
      rw [show R'/r = R/r + B by dsimp [R']; field_simp]
      have hh := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ B by linarith)
      linarith
    have hpow := Real.rpow_le_rpow (div_nonneg (hr.le.trans hR'.le) hr.le) hcmp hu₀
    rw [Real.mul_rpow (by linarith : 0 ≤ B+1) (by linarith : 0 ≤ R/r)] at hpow
    refine ⟨T, hcard.le.trans hpow, fun z hz => hcov z ⟨hz.1, ?_⟩⟩
    exact (show dist z x ≤ R from hz.2).trans (by dsimp [R']; nlinarith)
  have hbelow : BddBelow {v : ℝ | 0 ≤ v ∧ AssouadCover K v} := ⟨0, fun _ hv => hv.1⟩
  exact (not_lt_of_ge (csInf_le hbelow (show u ∈ {v : ℝ | 0 ≤ v ∧ AssouadCover K v}
    from ⟨hu₀, hall⟩))) hu

#print axioms Network.VectorSource.ambient_cover
#print axioms Network.VectorSource.assouad_large_packing
end Network.VectorSource
