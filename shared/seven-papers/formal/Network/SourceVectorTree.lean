import Network.SourceVectorCover

namespace Network.VectorSource
open Set Relation Filter
open scoped _root_.Topology
variable {m : ℕ}

structure SourceDigits (K : Set (Block m)) (p : ℕ) (ρ : ℝ) where
  tag : Block m → Stream p
  c : ℝ
  C : ℝ
  c_pos : 0 < c
  C_nonneg : 0 ≤ C
  upper : ∀ x ∈ K, ∀ y ∈ K, ∀ j, SamePrefix (tag x) (tag y) j →
    dist x y ≤ C * ρ ^ j
  lower : ∀ x ∈ K, ∀ y ∈ K, ∀ j, tag x j ≠ tag y j →
    c * ρ ^ j ≤ dist x y

def ChainAt {K : Set (Block m)} (r : ℝ) (x y : K) : Prop :=
  ReflTransGen (fun a b : K => dist a.val b.val ≤ r) x y

theorem chainAt_symm {K : Set (Block m)} {r : ℝ} {x y : K} (h : ChainAt r x y) :
    ChainAt r y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
    exact ih.head (by rwa [dist_comm])

theorem chainAt_mono {K : Set (Block m)} {r t : ℝ} (h : r ≤ t) {x y : K} :
    ChainAt r x y → ChainAt t x y := by
  intro hxy
  exact ReflTransGen.mono (r := fun a b : K => dist a.val b.val ≤ r)
    (p := fun a b : K => dist a.val b.val ≤ t) (fun _ _ hh => hh.trans h) x y hxy


/-- Quantitative chain form of uniform disconnectedness. -/
def UniformlyDisconnected (K : Set (Block m)) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ r > (0 : ℝ), ∀ x y : K, ChainAt r x y →
    dist x.val y.val ≤ D * r

def chainClass {K : Set (Block m)} (r : ℝ) (x : K) : Set K := {y | ChainAt r x y}

theorem chainClass_eq {K : Set (Block m)} {r : ℝ} {x y : K} (h : ChainAt r x y) :
    chainClass r x = chainClass r y := by
  ext z
  exact ⟨fun hz => (chainAt_symm h).trans hz, fun hz => h.trans hz⟩

noncomputable def chainRep {K : Set (Block m)} (r : ℝ) (x : K) : K :=
  Classical.choose (show (chainClass r x).Nonempty from ⟨x, ReflTransGen.refl⟩)

theorem chainRep_spec {K : Set (Block m)} (r : ℝ) (x : K) : ChainAt r x (chainRep r x) :=
  Classical.choose_spec (show (chainClass r x).Nonempty from ⟨x, ReflTransGen.refl⟩)

theorem chainRep_eq {K : Set (Block m)} {r : ℝ} {x y : K} (h : ChainAt r x y) :
    chainRep r x = chainRep r y := by
  classical
  let pick (S : Set K) : Option K :=
    if hS : S.Nonempty then some (Classical.choose hS) else none
  have hv (z : K) : pick (chainClass r z) = some (chainRep r z) :=
    dite_eq_left (show (chainClass r z).Nonempty from ⟨z, ReflTransGen.refl⟩)
  exact Option.some.inj ((hv x).symm.trans ((congrArg pick (chainClass_eq h)).trans (hv y)))

noncomputable def centerNumber (p : ℕ) [NeZero p] (T : Finset (Block m)) (hT : T.card ≤ p)
    (c : Block m) : Fin p :=
  if hc : c ∈ T then Fin.castLE hT (T.equivFin ⟨c,hc⟩) else 0

theorem centerNumber_inj {p : ℕ} [NeZero p] (T : Finset (Block m)) (hT : T.card ≤ p)
    {c e : Block m} (hc : c ∈ T) (he : e ∈ T) (h : centerNumber p T hT c = centerNumber p T hT e) :
    c = e := by
  unfold centerNumber at h
  rw [dite_eq_left hc, dite_eq_left he] at h
  exact congrArg Subtype.val (T.equivFin.injective (Fin.castLE_injective _ h))

set_option maxHeartbeats 1600000 in
/-- Construct a nested separated source representation, with a quantitative bound
    on the digit alphabet at every branching level. -/
theorem separated_source_digits {K : Set (Block m)} {u : ℝ} (hK : IsCompact K)
    (hUD : UniformlyDisconnected K) (hcover : AssouadCover K u) :
    ∃ A D : ℝ, 0 < A ∧ 1 ≤ D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        Nonempty (SourceDigits K (max 1 ⌈A * (3*D/ρ)^u⌉₊) ρ) := by
  classical
  obtain ⟨D, hD, hchain⟩ := hUD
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
  have hcard (j : ℕ) (a : K) : ∃ T : Finset (Block m), T.card ≤ p ∧
      ∀ z ∈ K ∩ Metric.closedBall a.val (D*t j), ∃ c ∈ T, dist z c ≤ t (j+1)/3 := by
    obtain ⟨T, hT, hc⟩ := hnet a.val a.property (D*t j) (t (j+1)/3)
      (by positivity) (hlarge j)
    have hcast : (T.card : ℝ) ≤ (p : ℝ) := hT.trans (by
      rw [hratio]
      exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈A * (3*D/ρ)^u⌉₊)))
    exact ⟨T, by exact_mod_cast hcast, hc⟩
  choose net hn hcoverNet using hcard
  let loc (j : ℕ) (a z : K) : Block m :=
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
  let rawTag (x : Block m) (j : ℕ) : Fin p := if hx : x ∈ K then tag j ⟨x,hx⟩ else 0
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

theorem compatible_radix {K : Set (Block m)} (hK : IsCompact K) {v : ℝ}
    (hv : assouadDim K < v) (hUD : UniformlyDisconnected K) :
    ∃ (p M : ℕ) (ρ : ℝ), 0 < p ∧ 1 < M ∧ 0 < ρ ∧ ρ < 1 ∧
      ((M : ℝ) / (1-ρ)) * ρ ≤ 1/2 ∧ (p : ℝ) ≤ (M : ℝ)^v ∧
      Nonempty (SourceDigits K p ρ) := by
  let u := (assouadDim K + v)/2
  have huu : assouadDim K < u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u]; linarith
  obtain ⟨hu₀, hcover⟩ := assouad_cover_above huu
  obtain ⟨A, D, hA, hD, htree⟩ :=
    separated_source_digits hK hUD hcover
  let C := A*(12*D)^u
  have hC : 0 ≤ C := by positivity
  have hlim : Tendsto (fun k : ℕ => (k : ℝ)^(v-u)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr huv)).comp tendsto_natCast_atTop_atTop
  have hEventually : ∀ᶠ M : ℕ in atTop, 2 ≤ M ∧ C+1 ≤ (M : ℝ)^(v-u) :=
    (eventually_ge_atTop 2).and (hlim.eventually_ge_atTop (C+1))
  obtain ⟨M, hM, hMU⟩ := hEventually.exists
  let ρ := 1/(4*(M : ℝ))
  have hM' : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ ≤ 1/4 := by
    dsimp [ρ]
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    linarith
  have hρ₁ : ρ < 1 := hρ'.trans_lt (by norm_num)
  let p := max 1 ⌈A*(3*D/ρ)^u⌉₊
  refine ⟨p, M, ρ, zero_lt_one.trans_le (le_max_left _ _), by omega, hρ, hρ₁, ?_, ?_,
    htree ρ hρ hρ₁⟩
  · have he : (M : ℝ)*ρ = 1/4 := by dsimp [ρ]; field_simp
    rw [div_mul_eq_mul_div, he]
    apply (div_le_iff₀ (sub_pos.mpr hρ₁)).mpr
    linarith
  · have hpow := Real.one_le_rpow hM'.le hu₀
    have hr : 3*D/ρ = (12*D)*(M : ℝ) := by
      dsimp [ρ]
      field_simp
      ring
    have hbase : A*(3*D/ρ)^u = C*(M : ℝ)^u := by
      dsimp [C]
      rw [hr, Real.mul_rpow (by positivity : 0 ≤ 12*D) (Nat.cast_nonneg M), mul_assoc]
    have hc₀ : 0 ≤ A*(3*D/ρ)^u := by positivity
    have hpc : (p : ℝ) ≤ A*(3*D/ρ)^u+1 := by
      dsimp [p]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (Nat.ceil_lt_add_one hc₀).le
    calc
      _ ≤ C*(M : ℝ)^u + 1 := hpc.trans_eq (by rw [hbase])
      _ ≤ (C+1)*(M : ℝ)^u := by rw [add_mul, one_mul]; linarith
      _ ≤ (M : ℝ)^(v-u)*(M : ℝ)^u :=
        mul_le_mul_of_nonneg_right hMU (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans hM')]; ring_nf

#print axioms Network.VectorSource.compatible_radix
end Network.VectorSource
