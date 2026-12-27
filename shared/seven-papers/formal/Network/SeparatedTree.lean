import Network.Assouad
import Network.DigitLift
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Network

open Set MeasureTheory Relation

def ChainAt {K : Set ℝ} (r : ℝ) (x y : K) : Prop :=
  ReflTransGen (fun a b : K => dist a.val b.val ≤ r) x y

theorem chainAt_symm {K : Set ℝ} {r : ℝ} {x y : K} (h : ChainAt r x y) :
    ChainAt r y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
    exact ih.head (by rwa [dist_comm])

theorem chainAt_mono {K : Set ℝ} {r t : ℝ} (h : r ≤ t) {x y : K} :
    ChainAt r x y → ChainAt t x y := by
  intro hxy
  exact ReflTransGen.mono (r := fun a b : K => dist a.val b.val ≤ r)
    (p := fun a b : K => dist a.val b.val ≤ t) (fun _ _ hh => hh.trans h) x y hxy

private abbrev LocalChain {K : Set ℝ} (x : K) (R r : ℝ) (y : K) :=
  ReflTransGen (fun a b : K => dist a.val b.val ≤ r ∧ dist b.val x.val ≤ R) x y

private theorem chain_first_exit {K : Set ℝ} {x y : K} {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (h : ChainAt r x y) :
    (LocalChain x R r y ∧ dist y.val x.val ≤ R) ∨
      ∃ z : K, R < dist z.val x.val ∧ LocalChain x (R+r) r z := by
  induction h with
  | refl => exact Or.inl ⟨ReflTransGen.refl, by simpa using hR⟩
  | @tail w y _ hwy ih =>
    rcases ih with ⟨hw, hwR⟩ | ⟨z, hz, hzc⟩
    · by_cases hy : dist y.val x.val ≤ R
      · exact Or.inl ⟨hw.tail ⟨hwy, hy⟩, hy⟩
      · exact Or.inr ⟨y, lt_of_not_ge hy,
          (ReflTransGen.mono (fun _ _ (hs : _ ∧ _) =>
            ⟨hs.1, hs.2.trans (show R ≤ R+r by linarith)⟩) x w hw).tail
            ⟨hwy, (dist_triangle y.val w.val x.val).trans (by
              rw [dist_comm y.val w.val]; linarith)⟩⟩
    · exact Or.inr ⟨z, hz, hzc⟩

private theorem between_dist_le {a b z r : ℝ} (hz : z ∈ uIcc a b) (h : dist a b ≤ r) :
    dist z b ≤ r := by
  rw [mem_uIcc] at hz
  rw [Real.dist_eq, abs_le] at h ⊢
  rcases hz with ⟨hz₁, hz₂⟩ | ⟨hz₁, hz₂⟩ <;> constructor <;> linarith [h.1,h.2]

private theorem localChain_cover_interval {K : Set ℝ} {x y : K} {R r : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (h : LocalChain x R r y) (T : Finset ℝ)
    (hT : ∀ z ∈ K ∩ Metric.closedBall x.val R, ∃ c ∈ T, dist z c ≤ r) :
    uIcc x.val y.val ⊆ ⋃ c ∈ T, Metric.closedBall c (2*r) := by
  induction h with
  | refl =>
    intro z hz
    have he : z = x.val := by simpa using hz
    subst z
    obtain ⟨c, hc, hcx⟩ := hT x.val ⟨x.property, by simpa using hR⟩
    exact mem_iUnion₂.mpr ⟨c, hc, (show dist x.val c ≤ 2*r by linarith)⟩
  | @tail w y _ hwy ih =>
    intro z hz
    rcases uIcc_subset_uIcc_union_uIcc (b := w.val) hz with h | h
    · exact ih h
    · obtain ⟨c, hc, hcy⟩ := hT y.val ⟨y.property, hwy.2⟩
      have hzy := between_dist_le h hwy.1
      exact mem_iUnion₂.mpr ⟨c, hc, (dist_triangle z y.val c).trans (by linarith)⟩

private theorem localChain_length {K : Set ℝ} {x y : K} {R r : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (h : LocalChain x R r y) (T : Finset ℝ)
    (hT : ∀ z ∈ K ∩ Metric.closedBall x.val R, ∃ c ∈ T, dist z c ≤ r) :
    dist y.val x.val ≤ (T.card : ℝ) * (4 * r) := by
  have hsub := localChain_cover_interval hr hR h T hT
  have hlen : volume (uIcc x.val y.val) ≤ ∑ t ∈ T, volume (Metric.closedBall t (2*r)) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have hu : volume (uIcc x.val y.val) = ENNReal.ofReal (dist y.val x.val) := by
    rw [← Icc_min_max, Real.volume_Icc, max_sub_min_eq_abs, ← Real.dist_eq,
      dist_comm]
  rw [hu] at hlen
  simp_rw [Real.volume_closedBall, show (2:ℝ)*(2*r) = 4*r by ring,
    Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul] at hlen
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlen

/-- A uniform Assouad upper exponent below one prevents a small-jump chain
    in the source from having large diameter. -/
theorem subcritical_chain_bound {K : Set ℝ} {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1)
    (hK : AssouadCover K u) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ r > (0 : ℝ), ∀ x y : K, ChainAt r x y →
      dist x.val y.val ≤ D * r := by
  obtain ⟨A, hA, hcover⟩ := hK
  let E := 4*A*(2:ℝ)^u + 1
  have hE : 1 ≤ E := le_add_of_nonneg_left (by positivity)
  let D := E ^ ((1-u)⁻¹)
  have hDu : D ^ (1-u) = E := by
    dsimp [D]
    rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ (by linarith : 1-u ≠ 0),
      Real.rpow_one]
  have hD : 1 ≤ D := Real.one_le_rpow hE (inv_nonneg.mpr (by linarith))
  have hp : (D+1)^u ≤ (2:ℝ)^u * D^u := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ D)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hu₀
  have hinder : 4*A*(D+1)^u < D := calc
    _ ≤ 4*A*((2:ℝ)^u * D^u) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ < E * D^u := by
      rw [← mul_assoc]
      apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos (by linarith) _)
      dsimp [E]
      linarith
    _ = D := by
      rw [← hDu, ← Real.rpow_add (by linarith : 0 < D)]
      simp
  refine ⟨D, hD, ?_⟩
  intro r hr x y hxy
  by_contra! hcontra
  rw [dist_comm] at hcontra
  rcases chain_first_exit (show 0 ≤ D*r by positivity) hr.le hxy with h | ⟨z, hz, hzc⟩
  · exact (not_lt_of_ge h.2) hcontra
  · have hr' : r < D*r+r := by nlinarith [mul_pos (show 0 < D by linarith) hr]
    obtain ⟨T, hcard, hT⟩ := hcover x.val x.property (D*r+r) r hr hr'
    have hratio : (D*r+r)/r = D+1 := by field_simp
    rw [hratio] at hcard
    have hlen := localChain_length hr.le (by linarith) hzc T hT
    have hle := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4*r by positivity)
    have hlt := mul_lt_mul_of_pos_right hinder hr
    ring_nf at hle hlt
    linarith

#print axioms Network.subcritical_chain_bound

def chainClass {K : Set ℝ} (r : ℝ) (x : K) : Set K := {y | ChainAt r x y}

theorem chainClass_eq {K : Set ℝ} {r : ℝ} {x y : K} (h : ChainAt r x y) :
    chainClass r x = chainClass r y := by
  ext z
  exact ⟨fun hz => (chainAt_symm h).trans hz, fun hz => h.trans hz⟩

noncomputable def chainRep {K : Set ℝ} (r : ℝ) (x : K) : K :=
  Classical.choose (show (chainClass r x).Nonempty from ⟨x, ReflTransGen.refl⟩)

theorem chainRep_spec {K : Set ℝ} (r : ℝ) (x : K) : ChainAt r x (chainRep r x) :=
  Classical.choose_spec (show (chainClass r x).Nonempty from ⟨x, ReflTransGen.refl⟩)

theorem chainRep_eq {K : Set ℝ} {r : ℝ} {x y : K} (h : ChainAt r x y) :
    chainRep r x = chainRep r y := by
  classical
  let pick (S : Set K) : Option K :=
    if hS : S.Nonempty then some (Classical.choose hS) else none
  have hv (z : K) : pick (chainClass r z) = some (chainRep r z) :=
    dite_eq_left (show (chainClass r z).Nonempty from ⟨z, ReflTransGen.refl⟩)
  exact Option.some.inj ((hv x).symm.trans ((congrArg pick (chainClass_eq h)).trans (hv y)))

noncomputable def centerNumber (p : ℕ) [NeZero p] (T : Finset ℝ) (hT : T.card ≤ p)
    (c : ℝ) : Fin p :=
  if hc : c ∈ T then Fin.castLE hT (T.equivFin ⟨c,hc⟩) else 0

theorem centerNumber_inj {p : ℕ} [NeZero p] (T : Finset ℝ) (hT : T.card ≤ p)
    {c e : ℝ} (hc : c ∈ T) (he : e ∈ T) (h : centerNumber p T hT c = centerNumber p T hT e) :
    c = e := by
  unfold centerNumber at h
  rw [dite_eq_left hc, dite_eq_left he] at h
  exact congrArg Subtype.val (T.equivFin.injective (Fin.castLE_injective _ h))

set_option maxHeartbeats 1600000 in
/-- Construct a nested separated source representation, with a quantitative bound
    on the digit alphabet at every branching level. -/
theorem separated_source_digits {K : Set ℝ} {u : ℝ} (hK : IsCompact K)
    (hu : 0 ≤ u) (hu₁ : u < 1) (hcover : AssouadCover K u) :
    ∃ A D : ℝ, 0 < A ∧ 1 ≤ D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        Nonempty (SourceDigits K (max 1 ⌈A * (3*D/ρ)^u⌉₊) ρ) := by
  classical
  obtain ⟨D, hD, hchain⟩ := subcritical_chain_bound hu hu₁ hcover
  obtain ⟨A, hA, hnet⟩ := hcover
  refine ⟨A, D, hA, hD, ?_⟩
  intro ρ hρ hρ₁
  let p := max 1 ⌈A * (3*D/ρ)^u⌉₊
  have hp : 0 < p := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let : NeZero p := ⟨hp.ne'⟩
  let B := Metric.diam K + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one
  let t (j : ℕ) := B * ρ ^ j
  have ht (j : ℕ) : 0 < t j := mul_pos hB (pow_pos hρ _)
  have hts (j : ℕ) : t (j+1) = t j * ρ := by simp [t, pow_succ, mul_assoc]
  have hdec (j : ℕ) : t (j+1) ≤ t j := by
    rw [hts]; exact mul_le_of_le_one_right (ht j).le hρ₁.le
  have hlarge (j : ℕ) : t (j+1)/3 < D*t j := by
    have hD' := le_mul_of_one_le_left (ht j).le hD
    linarith [hdec j, ht (j+1)]
  have hratio (j : ℕ) : (D*t j)/(t (j+1)/3) = 3*D/ρ := by
    rw [hts]
    field_simp [(ht j).ne', hρ.ne']
  have hcard (j : ℕ) (a : K) : ∃ T : Finset ℝ, T.card ≤ p ∧
      ∀ z ∈ K ∩ Metric.closedBall a.val (D*t j), ∃ c ∈ T, dist z c ≤ t (j+1)/3 := by
    obtain ⟨T, hT, hc⟩ := hnet a.val a.property (D*t j) (t (j+1)/3)
      (by positivity) (hlarge j)
    have hcast : (T.card : ℝ) ≤ (p : ℝ) := hT.trans (by
      rw [hratio]
      exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈A * (3*D/ρ)^u⌉₊)))
    exact ⟨T, by exact_mod_cast hcast, hc⟩
  choose net hn hcoverNet using hcard
  let loc (j : ℕ) (a z : K) : ℝ :=
    if h : ∃ c ∈ net j a, dist z.val c ≤ t (j+1)/3 then Classical.choose h else 0
  have hloc (j : ℕ) (a z : K) (hz : dist z.val a.val ≤ D*t j) :
      loc j a z ∈ net j a ∧ dist z.val (loc j a z) ≤ t (j+1)/3 := by
    have h := hcoverNet j a z.val ⟨z.property, hz⟩
    exact (show loc j a z = Classical.choose h from dite_eq_left h) ▸ Classical.choose_spec h
  let parent (j : ℕ) (x : K) := chainRep (t j) x
  let tag (j : ℕ) (x : K) : Fin p :=
    let a := parent j x
    centerNumber p (net j a) (hn j a) (loc j a (parent (j+1) x))
  have hback (j : ℕ) (x : K) : ChainAt (t j) (parent (j+1) x) x :=
    chainAt_symm (chainAt_mono (hdec j) (chainRep_spec _ x))
  have hchild (j : ℕ) (x : K) : dist (parent (j+1) x).val (parent j x).val ≤ D*t j :=
    hchain _ (ht j) _ _ ((hback j x).trans (chainRep_spec _ x))
  have hprefix (x y : K) (j : ℕ) (h : ∀ l < j, tag l x = tag l y) :
      ChainAt (t j) x y := by
    induction j with
    | zero =>
      apply ReflTransGen.single
      have hd := Metric.dist_le_diam_of_mem hK.isBounded x.property y.property
      change dist x.val y.val ≤ t 0
      simpa [t, B] using hd.trans (le_add_of_nonneg_right zero_le_one)
    | succ j ih =>
      have hpcl := ih fun l hl => h l (Nat.lt_succ_of_lt hl)
      have he : parent j x = parent j y := chainRep_eq hpcl
      have hxloc := hloc j (parent j x) (parent (j+1) x) (hchild j x)
      have hyloc := hloc j (parent j y) (parent (j+1) y) (hchild j y)
      rw [← he] at hyloc
      have hlab := h j (Nat.lt_succ_self j)
      dsimp only [tag] at hlab
      rw [← he] at hlab
      have hl := centerNumber_inj _ _ hxloc.1 hyloc.1 hlab
      have hsep : dist (parent (j+1) x).val (parent (j+1) y).val ≤ t (j+1) :=
        (dist_triangle _ (loc j (parent j x) (parent (j+1) x)) _).trans (by
          have hh : dist (loc j (parent j x) (parent (j+1) x)) (parent (j+1) y).val ≤
              t (j+1) / 3 := by rw [hl, dist_comm]; exact hyloc.2
          linarith [hxloc.2, hh, ht (j+1)])
      have hconnect : ChainAt (t (j+1)) (parent (j+1) x) (parent (j+1) y) :=
        ReflTransGen.single hsep
      exact (chainRep_spec _ x).trans (hconnect.trans (chainAt_symm (chainRep_spec _ y)))
  let rawTag (x : ℝ) (j : ℕ) : Fin p := if hx : x ∈ K then tag j ⟨x,hx⟩ else 0
  refine ⟨⟨rawTag, B*ρ, D*B, mul_pos hB hρ, by positivity, ?_, ?_⟩⟩
  · intro x hx y hy j h
    have hcl := hprefix ⟨x,hx⟩ ⟨y,hy⟩ j fun l hl => by
      simpa only [rawTag, dite_eq_left hx, dite_eq_left hy] using h l hl
    calc
      _ ≤ D*t j := hchain _ (ht j) _ _ hcl
      _ = _ := by simp [t, mul_assoc]
  · intro x hx y hy j h
    have hh : tag j ⟨x,hx⟩ ≠ tag j ⟨y,hy⟩ := by
      simpa only [rawTag, dite_eq_left hx, dite_eq_left hy] using h
    have hd : t (j+1) ≤ dist x y := by
      by_contra! hlt
      have hcl : ChainAt (t (j+1)) (⟨x,hx⟩ : K) ⟨y,hy⟩ := ReflTransGen.single hlt.le
      have hpar : parent j ⟨x,hx⟩ = parent j ⟨y,hy⟩ := chainRep_eq (chainAt_mono (hdec j) hcl)
      have hchi : parent (j+1) ⟨x,hx⟩ = parent (j+1) ⟨y,hy⟩ := chainRep_eq hcl
      apply hh
      dsimp only [tag]
      rw [hpar, hchi]
    exact (show B * ρ * ρ ^ j = t (j+1) by rw [hts]; dsimp [t]; ring).trans_le hd

#print axioms Network.separated_source_digits

end Network
