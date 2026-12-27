import Network.LanguageTheorems

namespace Network.Language
open Set
open scoped NNReal Classical
noncomputable section

/-- A definable nonexpanding retraction onto a gate's original domain. -/
structure GateRetraction (D : FormatDefinability) {P : Type} [MetricSpace P] (A : Set P) where
  clip : P → P
  definable : D.Map clip
  lipschitz : LipschitzWith 1 clip
  lands : ∀ x, clip x ∈ A
  fixes : EqOn clip id A

def clipReal (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem clipReal_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clipReal lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem clipReal_eq {lo hi x : ℝ} (h : x ∈ Icc lo hi) : clipReal lo hi x = x := by
  rw [clipReal, min_eq_right h.2, max_eq_right h.1]

theorem clipReal_lip (lo hi : ℝ) : LipschitzWith 1 (clipReal lo hi) := by
  have he : clipReal lo hi = fun x => max (min x hi) lo := by
    funext x
    rw [clipReal,max_comm,min_comm hi]
  rw [he]
  exact (LipschitzWith.id.min_const hi).max_const lo

variable {S : Signature} {D : FormatDefinability} (M : Interprets S D)

include M in
private theorem ite_map {X : Type} {A : Set X} {g h : X → ℝ} (hA : D.Rel A)
    (hg : D.Map g) (hh : D.Map h) : D.Map (fun x => if x ∈ A then g x else h x) := by
  classical
  apply M.graph
  let Q : Set (X × ℝ) := Prod.fst ⁻¹' A
  let E : Set (X × ℝ) := {z | g z.1 = z.2}
  let F : Set (X × ℝ) := {z | h z.1 = z.2}
  have he : D.Rel E := D.equal (D.comp D.fst hg) D.snd
  have hf : D.Rel F := D.equal (D.comp D.fst hh) D.snd
  have hq : D.Rel Q := M.pull D.fst hA
  have hrel := M.neg (M.conj (M.neg (M.conj hq he)) (M.neg (M.conj (M.neg hq) hf)))
  convert hrel using 1
  ext z
  by_cases hz : z.1 ∈ A <;> simp [Q,E,F,hz]

include M in
theorem clipReal_definable (lo hi : ℝ) : D.Map (clipReal lo hi) := by
  have lt (c : ℝ) : D.Rel {x : ℝ | x < c} := M.pull (D.pair M.scalar (M.const c)) M.lt
  have hmin : D.Map (fun x : ℝ => min hi x) := by
    have h := ite_map M (lt hi) M.scalar (M.const hi)
    convert h using 1
    funext x
    by_cases hx : x < hi
    · simp [hx, min_eq_right hx.le]
    · simp [hx, min_eq_left (le_of_not_gt hx)]
  have hmax : D.Map (fun x : ℝ => max lo x) := by
    have h := ite_map M (lt lo) (M.const lo) M.scalar
    convert h using 1
    funext x
    by_cases hx : x < lo
    · simp [hx, max_eq_left hx.le]
    · simp [hx, max_eq_right (le_of_not_gt hx)]
  exact D.comp hmin hmax

include M in
private theorem interval_rel {X : Type} {f : X → ℝ} (hf : D.Map f) (lo hi : ℝ) :
    D.Rel {x | lo ≤ f x ∧ f x ≤ hi} := by
  have hlo : D.Rel {x | lo ≤ f x} := by
    convert M.neg (M.pull (D.pair hf (M.const lo)) M.lt) using 1
    ext x
    simp
  have hhi : D.Rel {x | f x ≤ hi} := by
    convert M.neg (M.pull (D.pair (M.const hi) hf) M.lt) using 1
    ext x
    simp
  exact M.conj hlo hhi

section Ports
variable {s n : ℕ} {G : Topology s n} {d : Fin s → ℕ} {b : Fin n → ℕ} {v : Fin n}

/-- Clip the raw coordinates and the incoming-wire coordinates separately. -/
def clipPort (lo hi p : Port G d b v) : Port G d b v :=
  (fun i j => clipReal (lo.1 i j) (hi.1 i j) (p.1 i j),
    fun i j => clipReal (lo.2 i j) (hi.2 i j) (p.2 i j))

theorem clipPort_mem {lo hi : Port G d b v} (h : lo ≤ hi) (p : Port G d b v) :
    clipPort lo hi p ∈ Icc lo hi :=
  ⟨⟨fun i j => (clipReal_mem (h.1 i j) _).1,fun i j => (clipReal_mem (h.2 i j) _).1⟩,
    ⟨fun i j => (clipReal_mem (h.1 i j) _).2,fun i j => (clipReal_mem (h.2 i j) _).2⟩⟩

theorem clipPort_eq {lo hi p : Port G d b v} (h : p ∈ Icc lo hi) : clipPort lo hi p = p :=
  Prod.ext (funext fun i => funext fun j => clipReal_eq ⟨h.1.1 i j,h.2.1 i j⟩)
    (funext fun i => funext fun j => clipReal_eq ⟨h.1.2 i j,h.2.2 i j⟩)

theorem clipPort_lip (lo hi : Port G d b v) : LipschitzWith 1 (clipPort lo hi) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [NNReal.coe_one,one_mul,Prod.dist_eq]
  apply max_le
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    exact ((clipReal_lip (lo.1 i j) (hi.1 i j)).dist_le_mul _ _).trans (by
      rw [NNReal.coe_one,one_mul]
      exact (dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans (by
        rw [Prod.dist_eq]; exact le_max_left _ _)))
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    exact ((clipReal_lip (lo.2 i j) (hi.2 i j)).dist_le_mul _ _).trans (by
      rw [NNReal.coe_one,one_mul]
      exact (dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans (by
        rw [Prod.dist_eq]; exact le_max_right _ _)))

private theorem raw_coord (i : G.raw v) (j : Fin (d i.val)) :
    D.Map (fun p : Port G d b v => p.1 i j) := by
  have h : D.Map (fun p : Port G d b v => p.1 i) := D.comp D.fst (D.eval i)
  have e : D.Map (fun x : Block (d i.val) => x j) := D.eval j
  exact D.comp h e

private theorem wire_coord (i : G.incoming v) (j : Fin (outputDim G d b i.val)) :
    D.Map (fun p : Port G d b v => p.2 i j) := by
  have h : D.Map (fun p : Port G d b v => p.2 i) := D.comp D.snd (D.eval i)
  have e : D.Map (fun x : Block (outputDim G d b i.val) => x j) := D.eval j
  exact D.comp h e

include M in
theorem clipPort_definable (lo hi : Port G d b v) : D.Map (clipPort lo hi) :=
  D.pair (D.tuple fun i => D.tuple fun j => D.comp (g := clipReal (lo.1 i j) (hi.1 i j))
    (raw_coord i j) (clipReal_definable M _ _))
    (D.tuple fun i => D.tuple fun j => D.comp (g := clipReal (lo.2 i j) (hi.2 i j))
      (wire_coord i j) (clipReal_definable M _ _))

include M in
theorem portIcc_definable (lo hi : Port G d b v) : D.Rel (Icc lo hi) := by
  let R (i : G.raw v) (j : Fin (d i.val)) := {p : Port G d b v | lo.1 i j ≤ p.1 i j ∧ p.1 i j ≤ hi.1 i j}
  let W (i : G.incoming v) (j : Fin (outputDim G d b i.val)) :=
    {p : Port G d b v | lo.2 i j ≤ p.2 i j ∧ p.2 i j ≤ hi.2 i j}
  have hr := D.all (fun i => ⋂ j, R i j) (fun i => D.all (R i)
    (fun j => interval_rel M (raw_coord i j) (lo.1 i j) (hi.1 i j)))
  have hw := D.all (fun i => ⋂ j, W i j) (fun i => D.all (W i)
    (fun j => interval_rel M (wire_coord i j) (lo.2 i j) (hi.2 i j)))
  have h : Icc lo hi = (⋂ i, ⋂ j, R i j) ∩ (⋂ i, ⋂ j, W i j) := by
    ext p
    simp only [mem_Icc,mem_inter_iff,mem_iInter,Prod.le_def,Pi.le_def,R,W,mem_ofPred_eq]
    exact ⟨fun h => ⟨fun i j => ⟨h.1.1 i j,h.2.1 i j⟩,fun i j => ⟨h.1.2 i j,h.2.2 i j⟩⟩,
      fun h => ⟨⟨fun i j => (h.1 i j).1,fun i j => (h.2 i j).1⟩,
        ⟨fun i j => (h.1 i j).2,fun i j => (h.2 i j).2⟩⟩⟩
  rw [h]
  exact M.conj hr hw

def portRetraction (lo hi : Port G d b v) (h : lo ≤ hi) : GateRetraction D (Icc lo hi) :=
  ⟨clipPort lo hi,clipPort_definable M lo hi,clipPort_lip lo hi,clipPort_mem h,
    fun _ hp => clipPort_eq hp⟩

end Ports
end
#print axioms portRetraction
end Network.Language
