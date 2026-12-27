import Network.SourceVectorFull
import Network.SourceVectorZero

namespace Network.VectorSource
open Filter Set
open scoped _root_.Topology

variable {m s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

noncomputable def symbolEuclidean (x y : Block m) : ℝ := Real.sqrt (∑ j, (x j-y j)^2)

theorem symbolEuclidean_bounds (x y : Block m) :
    dist x y ≤ symbolEuclidean x y ∧ symbolEuclidean x y ≤ ((m:ℝ)+1)*dist x y := by
  constructor
  · apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
    intro i
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => (x j-y j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.dist_eq]
    exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  · rw [symbolEuclidean,Real.sqrt_le_iff]
    constructor
    · positivity
    · have hu : (∑ i, (x i-y i)^2) ≤ (m:ℝ)*dist x y^2 := by
        calc
          _ ≤ ∑ _ : Fin m, dist x y^2 := by
            apply Finset.sum_le_sum
            intro i _
            have h := dist_le_pi_dist x y i
            rw [Real.dist_eq] at h
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = _ := by simp [nsmul_eq_mul]
      refine hu.trans ?_
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m:ℝ)]

def EuclideanAssouadCover (K : Set (Block m)) (u : ℝ) : Prop :=
  ∃ A > (0:ℝ), ∀ x ∈ K, ∀ R r : ℝ, 0 < r → r < R →
    ∃ T : Finset (Block m), (T.card:ℝ) ≤ A*(R/r)^u ∧
      ∀ z ∈ K, symbolEuclidean z x ≤ R → ∃ c ∈ T, symbolEuclidean z c ≤ r

theorem euclidean_assouad_cover (K : Set (Block m)) (u : ℝ) :
    EuclideanAssouadCover K u ↔ AssouadCover K u := by
  let C := (m:ℝ)+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  constructor
  · rintro ⟨A,hA,hcov⟩
    refine ⟨A*C^u,mul_pos hA (Real.rpow_pos_of_pos hC _),fun x hx R r hr hR => ?_⟩
    have h : r < C*R := hR.trans_le (le_mul_of_one_le_left (hr.le.trans hR.le) hC1)
    obtain ⟨T,hT,hcover⟩ := hcov x hx (C*R) r hr h
    refine ⟨T,?_ ,fun z hz => ?_⟩
    · rwa [mul_div_assoc,Real.mul_rpow hC.le (div_nonneg (hr.le.trans hR.le) hr.le),← mul_assoc] at hT
    · obtain ⟨c,hc,hzc⟩ := hcover z hz.1 ((symbolEuclidean_bounds _ _).2.trans
        (mul_le_mul_of_nonneg_left hz.2 hC.le))
      exact ⟨c,hc,(symbolEuclidean_bounds _ _).1.trans hzc⟩
  · rintro ⟨A,hA,hcov⟩
    refine ⟨A*C^u,mul_pos hA (Real.rpow_pos_of_pos hC _),fun x hx R r hr hR => ?_⟩
    have h : r/C < R := (div_le_self hr.le hC1).trans_lt hR
    obtain ⟨T,hT,hcover⟩ := hcov x hx R (r/C) (div_pos hr hC) h
    refine ⟨T,?_ ,fun z hz hzx => ?_⟩
    · have he : R/(r/C) = C*(R/r) := by field_simp
      rwa [he,Real.mul_rpow hC.le (div_nonneg (hr.le.trans hR.le) hr.le),← mul_assoc] at hT
    · obtain ⟨c,hc,hzc⟩ := hcover z ⟨hz,(symbolEuclidean_bounds _ _).1.trans hzx⟩
      refine ⟨c,hc,(symbolEuclidean_bounds _ _).2.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left hzc hC.le).trans_eq (by field_simp)

def EuclideanUniformlyDisconnected (K : Set (Block m)) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ r > (0:ℝ), ∀ x y : K,
    Relation.ReflTransGen (fun a b : K => symbolEuclidean a.val b.val ≤ r) x y →
    symbolEuclidean x.val y.val ≤ D*r

theorem euclidean_disconnected (K : Set (Block m)) :
    EuclideanUniformlyDisconnected K ↔ UniformlyDisconnected K := by
  let C := (m:ℝ)+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  constructor
  · rintro ⟨D,hD,hd⟩
    refine ⟨D*C,one_le_mul_of_one_le_of_one_le hD hC1,fun r hr x y hc => ?_⟩
    have he : Relation.ReflTransGen (fun a b : K => symbolEuclidean a.val b.val ≤ C*r) x y :=
      Relation.ReflTransGen.mono (fun a b h => (symbolEuclidean_bounds _ _).2.trans
        (mul_le_mul_of_nonneg_left h hC.le)) x y hc
    exact (symbolEuclidean_bounds _ _).1.trans ((hd _ (mul_pos hC hr) x y he).trans_eq (by ring))
  · rintro ⟨D,hD,hd⟩
    refine ⟨C*D,one_le_mul_of_one_le_of_one_le hC1 hD,fun r hr x y hc => ?_⟩
    have he : ChainAt r x y := Relation.ReflTransGen.mono
      (fun a b h => (symbolEuclidean_bounds _ _).1.trans h) x y hc
    exact (symbolEuclidean_bounds _ _).2.trans
      ((mul_le_mul_of_nonneg_left (hd _ hr x y he) hC.le).trans_eq (by ring))

private theorem block_symbols_iff {k : ℕ} (x y : Block (k*m)) {r : ℝ} (hr : 0 ≤ r) :
    dist x y ≤ r ↔ ∀ j : Fin k, dist (symbol x j) (symbol y j) ≤ r := by
  constructor
  · intro h j
    exact (dist_pi_le_iff hr).mpr fun i => (dist_le_pi_dist x y _).trans h
  · intro h
    apply (dist_pi_le_iff hr).mpr
    intro i
    obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (dist_le_pi_dist (symbol x j) (symbol y j) k).trans (h j)

abbrev VInputs (G : Topology s n) (m : ℕ) (d : Fin s → ℕ) (b : Fin n → ℕ) (v : Fin n) :=
  Inputs G (fun i => Block (wide m d i)) (fun w => Block (outputDim G (wide m d) b w)) v

def inputEuclideanLE {v : Fin n} (x y : VInputs G m d b v) (r : ℝ) : Prop :=
  (∀ i : G.raw v, ∀ j : Fin (d i), symbolEuclidean (symbol (x.1 i) j) (symbol (y.1 i) j) ≤ r) ∧
  ∀ w : G.incoming v, dist (x.2 w) (y.2 w) ≤ r

def demandBlock {v : Fin n} {i : Fin s} (h : G.demand v = some i) (x : Block (outputDim G (wide m d) b v)) :
    Block (d i*m) := fun j => x (Fin.cast (by simp [outputDim,h,wide]) j)

def outputEuclideanLE {v : Fin n} (x y : Block (outputDim G (wide m d) b v)) (r : ℝ) : Prop :=
  (G.demand v = none → dist x y ≤ r) ∧
  ∀ i (h : G.demand v = some i) (j : Fin (d i)),
    symbolEuclidean (symbol (demandBlock G h x) j) (symbol (demandBlock G h y) j) ≤ r

private theorem demandBlock_dist {v : Fin n} {i : Fin s} (h : G.demand v = some i)
    (x y : Block (outputDim G (wide m d) b v)) : dist (demandBlock G h x) (demandBlock G h y) = dist x y := by
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist x y _) ?_
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  let e : Fin (d i*m) ≃ Fin (outputDim G (wide m d) b v) := finCongr (by simp [outputDim,h,wide])
  obtain ⟨k,rfl⟩ := e.surjective j
  exact dist_le_pi_dist (demandBlock G h x) (demandBlock G h y) k

private theorem input_sup {v : Fin n} {x y : VInputs G m d b v} {r : ℝ} (hr : 0 ≤ r)
    (h : inputEuclideanLE G x y r) : dist x y ≤ r := by
  rw [Prod.dist_eq,max_le_iff]
  exact ⟨(dist_pi_le_iff hr).mpr fun i => (block_symbols_iff (x.1 i) (y.1 i) hr).mpr
      fun j => (symbolEuclidean_bounds _ _).1.trans (h.1 i j),
    (dist_pi_le_iff hr).mpr h.2⟩

private theorem input_euclidean {v : Fin n} {x y : VInputs G m d b v} {r : ℝ} (hr : 0 ≤ r)
    (h : dist x y ≤ r) : inputEuclideanLE G x y (((m:ℝ)+1)*r) := by
  rw [Prod.dist_eq,max_le_iff] at h
  constructor
  · intro i j
    have hi := (dist_pi_le_iff hr).mp h.1 i
    exact (symbolEuclidean_bounds _ _).2.trans
      (mul_le_mul_of_nonneg_left ((block_symbols_iff _ _ hr).mp hi j) (by positivity))
  · intro w
    refine ((dist_pi_le_iff hr).mp h.2 w).trans ?_
    exact le_mul_of_one_le_left hr (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem output_sup {v : Fin n} {x y : Block (outputDim G (wide m d) b v)}
    {r : ℝ} (hr : 0 ≤ r) (h : outputEuclideanLE G x y r) : dist x y ≤ r := by
  cases he : G.demand v with
  | none => exact h.1 he
  | some i =>
    rw [← demandBlock_dist G he x y]
    exact (block_symbols_iff _ _ hr).mpr fun j => (symbolEuclidean_bounds _ _).1.trans (h.2 i he j)

private theorem output_euclidean {v : Fin n} {x y : Block (outputDim G (wide m d) b v)}
    {r : ℝ} (hr : 0 ≤ r) (h : dist x y ≤ r) : outputEuclideanLE G x y (((m:ℝ)+1)*r) := by
  refine ⟨fun _ => h.trans (le_mul_of_one_le_left hr (le_add_of_nonneg_left (Nat.cast_nonneg _))),fun i hi j => ?_⟩
  have h' : dist (demandBlock G hi x) (demandBlock G hi y) ≤ r := (demandBlock_dist G hi x y).le.trans h
  exact (symbolEuclidean_bounds _ _).2.trans
    (mul_le_mul_of_nonneg_left ((block_symbols_iff _ _ hr).mp h' j) (by positivity))

/-- Sup over ports and symbols, with Euclidean norm within each fixed-size
    source symbol and each decoded symbol. Scalar wire coordinates are unchanged. -/
def EuclideanGains (L : Fin n → NNReal) (f : Analog G (wide m d) b) : Prop :=
  ∀ v (x y : VInputs G m d b v) r, 0 ≤ r → inputEuclideanLE G x y r →
    outputEuclideanLE G (f v x) (f v y) ((L v:ℝ)*r)

theorem euclidean_to_sup {f : Analog G (wide m d) b} {L : Fin n → NNReal} (hL : EuclideanGains G L f) :
    Gains G (fun v => ((m:NNReal)+1)*L v) f := by
  intro v
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := input_euclidean G dist_nonneg (le_rfl (a := dist x y))
  have hh := output_sup G (mul_nonneg (NNReal.coe_nonneg _) (by positivity)) (hL v x y _ (by positivity) h)
  convert hh using 1
  push_cast
  ring

theorem sup_to_euclidean {f : Analog G (wide m d) b} {L : Fin n → NNReal} (hL : Gains G L f) :
    EuclideanGains G (fun v => ((m:NNReal)+1)*L v) f := by
  intro v x y r hr h
  have hh := ((hL v).dist_le_mul x y).trans (mul_le_mul_of_nonneg_left (input_sup G hr h) (NNReal.coe_nonneg _))
  have he := output_euclidean G (mul_nonneg (NNReal.coe_nonneg _) hr) hh
  convert he using 1
  push_cast
  ring

/-- Same support, local ports and normalization, with the Euclidean symbol norm. -/
def EuclideanExactLimits (K : Set (Block m)) : Set (Rate G) :=
  {u | ∃ (d : ℕ → Fin s → ℕ) (b : ℕ → Fin n → ℕ) (N : ℕ → ℝ) (L : Fin n → NNReal),
    (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
    (∀ j, ∃ f : Analog G (wide m (d j)) (b j), Exact G K f ∧ EuclideanGains G L f) ∧
    Tendsto (fun j => normalized G (d j) (b j) (N j)) atTop (𝓝 u)}

theorem euclidean_region (K : Set (Block m)) : closure (EuclideanExactLimits G K) = ExactRegion G K := by
  congr 1
  ext z
  constructor
  · rintro ⟨d,b,N,L,hN,hNt,hf,hR⟩
    refine ⟨d,b,N,fun v => ((m:NNReal)+1)*L v,hN,hNt,fun j => ?_,hR⟩
    obtain ⟨f,he,hg⟩ := hf j
    exact ⟨f,he,euclidean_to_sup G hg⟩
  · rintro ⟨d,b,N,L,hN,hNt,hf,hR⟩
    refine ⟨d,b,N,fun v => ((m:NNReal)+1)*L v,hN,hNt,fun j => ?_,hR⟩
    obtain ⟨f,he,hg⟩ := hf j
    exact ⟨f,he,sup_to_euclidean G hg⟩

noncomputable def euclideanAssouadDim (K : Set (Block m)) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ EuclideanAssouadCover K u}

theorem euclidean_assouad_dim (K : Set (Block m)) : euclideanAssouadDim K = assouadDim K := by
  unfold euclideanAssouadDim assouadDim
  congr 1
  ext u
  exact and_congr_right fun _ => euclidean_assouad_cover K u

theorem euclidean_ud_region {K : Set (Block m)} (hK : IsCompact K)
    (hα : 0 < euclideanAssouadDim K) (hUD : EuclideanUniformlyDisconnected K) :
    closure (EuclideanExactLimits G K) = (scaleSource G (euclideanAssouadDim K)) ⁻¹' DiscreteRegion G := by
  rw [euclidean_assouad_dim] at hα ⊢
  rw [euclidean_region,ud_region G hK hα ((euclidean_disconnected K).mp hUD)]

theorem euclidean_full_region {K : Set (Block m)} (hm : 0 < m) (hd : euclideanAssouadDim K = m) :
    closure (EuclideanExactLimits G K) = (scaleSource G m) ⁻¹' LinearRegion G := by
  rw [euclidean_assouad_dim] at hd
  rw [euclidean_region,full_region G hm hd]

#print axioms Network.VectorSource.euclidean_region
#print axioms Network.VectorSource.euclidean_ud_region
#print axioms Network.VectorSource.euclidean_full_region
end Network.VectorSource
