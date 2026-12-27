import Network.SourceIndexBound

namespace Network.Source
open MeasureTheory

variable {s n r b m t : ℕ} {S : SideInfo s} {d : Fin s → ℕ}
  {A K : Set ℝ} {L : ℝ → Fin 2} {R γ W : ℝ}

structure Split (K A : Set ℝ) (L : ℝ → Fin 2) (γ : ℝ) : Prop where
  subset : A ⊆ K
  ne : A.Nonempty
  meas : Measurable L
  selected : ∀ x ∈ K, L x = 0 → x ∈ A
  sep : ∀ x ∈ K, ∀ y ∈ K, L x ≠ L y → γ ≤ dist x y
  pos : 0 < γ

private theorem within {k : ℕ} (hR : 0 ≤ R) (hr : ∀ x ∈ K, |x| ≤ R)
    (hw : 2*R ≤ W) {x y : Block k} (hx : ∀ i, x i ∈ K) (hy : ∀ i, y i ∈ K) :
    dist x y ≤ W := by
  apply (dist_pi_le_iff (by linarith : 0 ≤ W)).mpr
  intro i
  rw [Real.dist_eq]
  exact (abs_sub _ _).trans ((add_le_add (hr _ (hx i)) (hr _ (hy i))).trans
    (by linarith))

/- For a fixed separated binary split, the mask, selected payload and raw
    residual are all sent on the same broadcast wire. -/
set_option maxHeartbeats 2000000 in
theorem split_broadcast (H : Split K A L γ) (hR : 0 ≤ R) (hr : ∀ x ∈ K, |x| ≤ R)
    (hw : 2*R ≤ W) (hw' : 1 ≤ W) (ht : (2:ℝ)^t ≤ W)
    {f : Source d → Block b} (hf : IndexBound S (Supported A) f W)
    (hm : n ≤ t*m) (P : (Fin s → Block n) → Prop)
    (hs : ∀ x, P x → Supported K x)
    (h0 : ∀ x, P x → ∀ i, (slots (wordLabel L (x i)) 0).card ≤ d i)
    (h1 : ∀ x, P x → ∀ i, (slots (wordLabel L (x i)) 1).card ≤ r) :
    ∃ F : (Fin s → Block n) → Block (packedWidth s b r m),
      IndexBound S (d := fun _ => n) P F (W + W*W/γ) := by
  obtain ⟨a,ha⟩ := H.ne
  obtain ⟨flag,hflag,hsep⟩ := encode_mask hm
  let X := Fin s → Block n
  let mask (x : X) (i : Fin s) := wordLabel L (x i)
  let U (x : X) : Source d := fun i => collect (d i) a (mask x i) 0 (x i)
  let V (x : X) (i : Fin s) := collect r a (mask x i) 1 (x i)
  let M (x : X) (i : Fin s) := flag (mask x i)
  let F (x : X) := bundle (f (U x)) (V x) (M x)
  let C := W + W*W/γ
  have hp := H.pos
  have hw0 : 0 ≤ W := zero_le_one.trans hw'
  have hC : W ≤ C := le_add_of_nonneg_right (by positivity)
  have hC' := hw'.trans hC
  have hC0 := hw0.trans hC
  have hU (x : X) (hx : P x) : Supported A (U x) := fun i =>
    collect_mem ha (fun j hj => H.selected _ (hs x hx i j) hj)
  have hV (x : X) (hx : P x) (i : Fin s) : ∀ j, V x i j ∈ K :=
    collect_mem (H.subset ha) (fun j _ => hs x hx i j)
  have fit {x y : X} (he : mask x = mask y) (i : Fin s) :
      dist (U x i) (U y i) ≤ dist (x i) (y i) ∧ dist (V x i) (V y i) ≤ dist (x i) (y i) := by
    unfold U V
    rw [he]
    exact ⟨collect_dist ..,collect_dist ..⟩
  refine ⟨F,?_⟩
  constructor
  · intro x y hx hy
    apply (bundle_le (mul_nonneg hC0 dist_nonneg)).mpr
    have he := hf.enc _ _ (hU x hx) (hU y hy)
    by_cases h : mask x = mask y
    · have hd : dist (U x) (U y) ≤ dist x y :=
        (dist_pi_le_iff dist_nonneg).mpr fun i => (fit h i).1.trans (dist_le_pi_dist _ _ i)
      refine ⟨he.trans (mul_le_mul hC hd dist_nonneg hC0),fun i =>
        ((fit h i).2.trans (dist_le_pi_dist _ _ i)).trans
          (le_mul_of_one_le_left dist_nonneg hC'),fun i => ?_⟩
      unfold M
      rw [h,dist_self]
      exact mul_nonneg hC0 dist_nonneg
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
      have hd : γ ≤ dist x y := (H.sep _ (hs x hx i j) _ (hs y hy i j) hj).trans
        ((dist_le_pi_dist _ _ j).trans (dist_le_pi_dist _ _ i))
      have hu : dist (U x) (U y) ≤ W := (dist_pi_le_iff hw0).mpr fun i =>
        within hR hr hw (fun k => H.subset (hU x hx i k)) (fun k => H.subset (hU y hy i k))
      have hww : W*W ≤ C*dist x y :=
        ((div_le_iff₀ hp).mp (le_add_of_nonneg_left hw0)).trans
          (mul_le_mul_of_nonneg_left hd hC0)
      have hwe := (le_mul_of_one_le_left hw0 hw').trans hww
      exact ⟨he.trans ((mul_le_mul_of_nonneg_left hu hw0).trans hww),
        fun k => (within hR hr hw (hV x hx k) (hV y hy k)).trans hwe,
        fun k => ((hflag _ _).trans ht).trans hwe⟩
  · intro x y hx hy i D hD hside
    have hd := dist_nonneg.trans hD
    obtain ⟨hb,hr',hm'⟩ := (bundle_le hd).mp hD
    by_cases h : mask x = mask y
    · have hu := hf.dec _ _ (hU x hx) (hU y hy) i D hb
        (fun j hj => (fit h j).1.trans (hside j hj))
      apply (dist_pi_le_iff (mul_nonneg hC0 hd)).mpr
      intro j
      rcases show mask x i j = 0 ∨ mask x i j = 1 from by omega with hj|hj
      · refine (collect_recover a _ _ (h0 x hx i) j hj).trans ?_
        have hc := hu.trans (mul_le_mul_of_nonneg_right hC hd)
        unfold U at hc
        change dist (collect _ _ (mask x i) _ _) (collect _ _ (mask x i) _ _) ≤ _
        rwa [← h] at hc
      · refine (collect_recover a _ _ (h1 x hx i) j hj).trans ?_
        have hc := (hr' i).trans (le_mul_of_one_le_left hd hC')
        unfold V at hc
        change dist (collect _ _ (mask x i) _ _) (collect _ _ (mask x i) _ _) ≤ _
        rwa [← h] at hc
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      have hD' := (hsep _ _ hj).trans (hm' j)
      exact (within hR hr hw (hs x hx i) (hs y hy i)).trans
        (hC.trans (le_mul_of_one_le_right hC0 hD'))

#print axioms Network.Source.split_broadcast
end Network.Source
