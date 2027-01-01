import Article.Walsh

namespace ReadOnce
open Finset
noncomputable section
set_option maxHeartbeats 700000
variable {A B : Cube} {f : Func A} {g : Func B}

def effect (f : Func A) (i : A.I) : Func A :=
  fun x => (restrict f i false x - restrict f i true x)^2
def inf (f : Func A) (i : A.I) := avg (effect f i)
def total (f : Func A) := ∑ i, inf f i

theorem inf_ge (f : Func A) (i : A.I) : 0 ≤ inf f i :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) A.vol_pos.le

theorem inf_probability (h : Read f) (i : A.I) :
    inf f i = ((univ.filter (fun x => restrict f i false x ≠ restrict f i true x)).card:ℝ) / A.vol := by
  have e (x) : effect f i x =
      if restrict f i false x ≠ restrict f i true x then 1 else 0 := by
    rcases (h.fixed i false).binary x with a|a <;> rcases (h.fixed i true).binary x with b|b <;>
      norm_num [effect,a,b]
  rw [inf,avg]
  simp_rw [e]
  rw [sum_boole]

theorem flip_fix (i : A.I) (b : Bool) : restrict (neg f) i b = neg (restrict f i b) := rfl

theorem inf_neg (f : Func A) (i : A.I) : inf (neg f) i = inf f i := by
  have e : effect (neg f) i = effect f i := by
    funext x
    simp only [effect,flip_fix,neg]
    ring
  rw [inf,e,inf]

theorem left_fix (i : A.I) (b : Bool) :
    restrict (tensor f g) (Sum.inl i) b = tensor (restrict f i b) g := rfl

theorem right_fix (i : B.I) (b : Bool) :
    restrict (tensor f g) (Sum.inr i) b = tensor f (restrict g i b) := rfl

theorem inf_left (f : Func A) (h : Read g) (i : A.I) :
    inf (tensor f g) (Sum.inl i) = inf f i * avg g := by
  have e : effect (tensor f g) (Sum.inl i) = tensor (effect f i) g := by
    funext x
    simp only [effect,left_fix,tensor,←sub_mul,mul_pow]
    rcases h.binary x.2 with a|a <;> simp [a]
  exact (congrArg avg e).trans (avg_mul (effect f i) g)

theorem inf_right (h : Read f) (g : Func B) (i : B.I) :
    inf (tensor f g) (Sum.inr i) = avg f * inf g i := by
  have e : effect (tensor f g) (Sum.inr i) = tensor f (effect g i) := by
    funext x
    simp only [effect,right_fix,tensor,←mul_sub,mul_pow]
    rcases h.binary x.1 with a|a <;> simp [a]
  exact (congrArg avg e).trans (avg_mul f (effect g i))

@[simp] theorem avg_leaf : avg bitVal = 1/2 := by
  change (∑ b : Bool, if b then (1:ℝ) else 0) / (Fintype.card Bool:ℝ) = _
  norm_num [Fintype.sum_bool]

@[simp] theorem inf_leaf (i : Cube.bit.I) : inf bitVal i = 1 := by
  have e : effect bitVal i = fun _ => 1 := by
    funext x
    change ((0:ℝ)-1)^2 = 1
    norm_num
  rw [inf,e,avg_const]

theorem constant_inf (A : Cube) (i : A.I) (z : ℝ) : inf (A:=A) (fun _ => z) i = 0 := by
  simp [inf,avg,effect,restrict]

theorem fixed_const (A : Cube) (i : A.I) (z : ℝ) (b : Bool) :
    restrict (A:=A) (fun _ => z) i b = (fun _ => z) := rfl

theorem true_means (h : Read f) (i : A.I) :
    avg (restrict f i false) + avg (restrict f i true) = 2*avg f ∧
    |avg (restrict f i false) - avg (restrict f i true)| = inf f i := by
  induction h with
  | zero | zeroBit => simp [fixed_const,avg_const,constant_inf]
  | leaf =>
    change avg (A:=Cube.bit) (fun _ => 0) + avg (A:=Cube.bit) (fun _ => 1) = 2 * avg bitVal ∧
      |avg (A:=Cube.bit) (fun _ => 0) - avg (A:=Cube.bit) (fun _ => 1)| = inf bitVal i
    norm_num [avg_const]
  | flip h ih =>
    obtain ⟨a,b⟩ := ih i
    rw [flip_fix,flip_fix,avg_neg,avg_neg,avg_neg,inf_neg,sub_sub_sub_cancel_left,abs_sub_comm]
    exact ⟨by linarith,b⟩
  | @both X Y f g h j ih ij =>
    change X.I ⊕ Y.I at i
    cases i with
    | inl i =>
      rw [left_fix,left_fix,avg_mul,avg_mul,avg_mul,inf_left _ j,←add_mul,←sub_mul,
        abs_mul,abs_of_nonneg (bounds j.binary).1,(ih i).1,(ih i).2]
      exact ⟨mul_assoc _ _ _,rfl⟩
    | inr i =>
      rw [right_fix,right_fix,avg_mul,avg_mul,avg_mul,inf_right h,←mul_add,←mul_sub,
        abs_mul,abs_of_nonneg (bounds h.binary).1,(ij i).1,(ij i).2]
      exact ⟨by ring,rfl⟩

theorem admissible (h : Read f) (i : A.I) :
    inf f i ≤ 2*avg f ∧ inf f i ≤ 2*(1-avg f) := by
  obtain ⟨a,b⟩ := true_means h i
  have x := bounds (h.fixed i false).binary
  have y := bounds (h.fixed i true).binary
  rw [←b]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

end
end ReadOnce
