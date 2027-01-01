import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! C339 L34 entropy coupling, before the graph restriction equivalence.
Actual finite nonnegative masses, with the common cut label and a zero-mass
branch. No entropy inequality or claimed optimizer is taken as a premise. -/
namespace MFS.OddWheelCutLabelEntropy
open Finset
open scoped BigOperators
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

def band (la : A→C) (p : A→ℝ) (c : C) : ℝ :=
  ∑ a,if la a=c then p a else 0
def row (X : A→B→ℝ) (a : A) : ℝ := ∑ b,X a b
def col (X : A→B→ℝ) (b : B) : ℝ := ∑ a,X a b
def ent (p : A→ℝ) : ℝ := ∑ a,Real.negMulLog (p a)
def jointEnt (X : A→B→ℝ) : ℝ := ∑ a,∑ b,Real.negMulLog (X a b)

/-- Division by a zero label mass is literally zero, so zero cut labels
do not acquire an arbitrary conditional law. -/
def glue (la : A→C) (lb : B→C) (p : A→ℝ) (q : B→ℝ) (w : C→ℝ) (a : A) (b : B) : ℝ :=
  if la a=lb b then p a*q b/w (la a) else 0

omit [Fintype C] in
theorem le_band (la : A→C) (p : A→ℝ) (hp : ∀ a,0≤p a) (a : A) : p a≤band la p (la a) := by
  calc
    p a = (if la a=la a then p a else 0) := by simp
    _ ≤ _ := by
      unfold band
      apply single_le_sum (f:=fun x : A=>if la x=la a then p x else 0)
      · intro x _
        split
        · exact hp x
        · exact le_rfl
      · exact mem_univ a

omit [Fintype A] [Fintype B] [Fintype C] in
theorem glue_nonneg (la : A→C) (lb : B→C) (p : A→ℝ) (q : B→ℝ) (w : C→ℝ)
    (hp : ∀ a,0≤p a) (hq : ∀ b,0≤q b) (hw : ∀ c,0≤w c) (a : A) (b : B) :
    0≤glue la lb p q w a b := by
  unfold glue
  split
  · exact div_nonneg (mul_nonneg (hp a) (hq b)) (hw _)
  · exact le_rfl

omit [Fintype A] [Fintype B] [Fintype C] in
theorem glue_support (la : A→C) (lb : B→C) (p : A→ℝ) (q : B→ℝ) (w : C→ℝ)
    (a : A) (b : B) (hn : la a≠lb b) : glue la lb p q w a b=0 := by simp [glue,hn]

omit [Fintype C] in
theorem glue_row (la : A→C) (lb : B→C) (p : A→ℝ) (q : B→ℝ) (w : C→ℝ)
    (hp : ∀ a,0≤p a) (hle : ∀ c,band la p c=w c) (hre : ∀ c,band lb q c=w c) (a : A) :
    row (glue la lb p q w) a=p a := by
  have hh (b : B) : glue la lb p q w a b=(p a/w (la a))*
      (if lb b=la a then q b else 0) := by
    by_cases h : la a=lb b
    · rw [glue,if_pos h,if_pos h.symm]
      simp only [div_eq_mul_inv]
      ring
    · have h' : lb b≠la a := fun hh=>h hh.symm
      simp [glue,h,h']
  unfold row
  simp_rw [hh]
  rw [← Finset.mul_sum,show (∑ b,if lb b=la a then q b else 0)=w (la a) from hre _]
  by_cases h : w (la a)=0
  · have hpa := le_band la p hp a
    rw [hle,h] at hpa
    simp [h,le_antisymm hpa (hp a)]
  · exact div_mul_cancel₀ _ h

omit [Fintype C] in
theorem glue_col (la : A→C) (lb : B→C) (p : A→ℝ) (q : B→ℝ) (w : C→ℝ)
    (hq : ∀ b,0≤q b) (hle : ∀ c,band la p c=w c) (hre : ∀ c,band lb q c=w c) (b : B) :
    col (glue la lb p q w) b=q b := by
  have hh (a : A) : glue la lb p q w a b=(q b/w (lb b))*
      (if la a=lb b then p a else 0) := by
    by_cases h : la a=lb b
    · rw [glue,if_pos h,if_pos h,h]
      simp only [div_eq_mul_inv]
      ring
    · simp [glue,h]
  unfold col
  simp_rw [hh]
  rw [← Finset.mul_sum,show (∑ a,if la a=lb b then p a else 0)=w (lb b) from hle _]
  by_cases h : w (lb b)=0
  · have hqb := le_band lb q hq b
    rw [hre,h] at hqb
    simp [h,le_antisymm hqb (hq b)]
  · exact div_mul_cancel₀ _ h

private theorem add_parts_pos {X : A→B→ℝ} (hX : ∀ a b,0≤X a b)
    {a : A} {b : B} (h : 0<X a b) : 0<row X a ∧ 0<col X b :=
  ⟨h.trans_le (single_le_sum (fun i _=>hX a i) (mem_univ b)),
    h.trans_le (single_le_sum (fun i _=>hX i b) (mem_univ a))⟩

omit [Fintype C] in
theorem glue_pos_on_support (la : A→C) (lb : B→C) (p : A→ℝ) (q : B→ℝ) (w : C→ℝ)
    (hp : ∀ a,0≤p a) (hle : ∀ c,band la p c=w c)
    (X : A→B→ℝ) (hX : ∀ a b,0≤X a b) (hrow : ∀ a,row X a=p a)
    (hcol : ∀ b,col X b=q b) (hs : ∀ a b,la a≠lb b→X a b=0)
    (a : A) (b : B) (h : 0<X a b) :
    la a=lb b ∧ 0<p a ∧ 0<q b ∧ 0<w (la a) ∧ 0<glue la lb p q w a b := by
  have he : la a=lb b := by by_contra hn; exact h.ne' (hs a b hn)
  obtain ⟨h₁,h₂⟩ := add_parts_pos hX h
  rw [hrow] at h₁
  rw [hcol] at h₂
  have : p a≤w (la a) := hle _ ▸ le_band la p hp a
  have hw := h₁.trans_le this
  exact ⟨he,h₁,h₂,hw,by rw [glue,if_pos he]; exact div_pos (mul_pos h₁ h₂) hw⟩

private theorem group_label (la : A→C) (p : A→ℝ) (w : C→ℝ)
    (hle : ∀ c,band la p c=w c) (g : C→ℝ) :
    (∑ a,p a*g (la a))=∑ c,w c*g c := by
  calc
    _ = ∑ a,∑ c,(if la a=c then p a else 0)*g c := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = ∑ c,if la a=c then p a*g c else 0 := by simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro c _
          by_cases h : la a=c <;> simp [h]
    _ = ∑ c,∑ a,(if la a=c then p a else 0)*g c := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.sum_mul]
      exact congrArg (·*g c) (hle c)

def crossEnt (X Y : A→B→ℝ) : ℝ := ∑ a,∑ b,-X a b*Real.log (Y a b)

theorem crossEnt_glue (la : A→C) (lb : B→C) (p : A→ℝ) (q : B→ℝ) (w : C→ℝ)
    (hp : ∀ a,0≤p a) (hle : ∀ c,band la p c=w c)
    (X : A→B→ℝ) (hX : ∀ a b,0≤X a b) (hrow : ∀ a,row X a=p a)
    (hcol : ∀ b,col X b=q b) (hs : ∀ a b,la a≠lb b→X a b=0) :
    crossEnt X (glue la lb p q w)=ent p+ent q-ent w := by
  have hh (a : A) (b : B) : -X a b*Real.log (glue la lb p q w a b)=
      -X a b*Real.log (p a)+ -X a b*Real.log (q b)+X a b*Real.log (w (la a)) := by
    rcases (hX a b).eq_or_lt with h|h
    · simp [← h]
    · obtain ⟨he,hp',hq',hw',_⟩ := glue_pos_on_support la lb p q w hp hle X hX hrow hcol hs a b h
      rw [glue,if_pos he,Real.log_div (mul_ne_zero hp'.ne' hq'.ne') hw'.ne',
        Real.log_mul hp'.ne' hq'.ne']
      ring
  have left : (∑ a,∑ b,-X a b*Real.log (p a))=ent p := by
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul,Finset.sum_neg_distrib,show (∑ b,X a b)=p a from hrow a]
    rfl
  have right : (∑ a,∑ b,-X a b*Real.log (q b))=ent q := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul,Finset.sum_neg_distrib,show (∑ a,X a b)=q b from hcol b]
    rfl
  have middle : (∑ a,∑ b,X a b*Real.log (w (la a)))= -ent w := by
    have hh' (a : A) : (∑ b,X a b*Real.log (w (la a)))=p a*Real.log (w (la a)) := by
      rw [← Finset.sum_mul,show (∑ b,X a b)=p a from hrow a]
    simp_rw [hh']
    rw [group_label la p w hle (fun z=>Real.log (w z))]
    simp only [ent,Real.negMulLog,neg_mul,Finset.sum_neg_distrib,neg_neg]
  unfold crossEnt
  simp_rw [hh,Finset.sum_add_distrib]
  linarith only [left,right,middle]

private theorem entropy_tangent_bound {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hs : 0<x→0<y) : Real.negMulLog x≤ -x*Real.log y+(y-x) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,hy]
  · have hy' := hs h
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy' h)
    rw [Real.log_div hy'.ne' h.ne'] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog h.le
    simp only [mul_sub,mul_one] at hm
    rw [mul_div_cancel₀ _ h.ne'] at hm
    unfold Real.negMulLog
    linarith only [hm]

theorem glued_entropy_upper (la : A→C) (lb : B→C) (p : A→ℝ) (q : B→ℝ) (w : C→ℝ)
    (hp : ∀ a,0≤p a) (hq : ∀ b,0≤q b) (hw : ∀ c,0≤w c)
    (hle : ∀ c,band la p c=w c) (hre : ∀ c,band lb q c=w c)
    (X : A→B→ℝ) (hX : ∀ a b,0≤X a b) (hrow : ∀ a,row X a=p a)
    (hcol : ∀ b,col X b=q b) (hs : ∀ a b,la a≠lb b→X a b=0) :
    jointEnt X≤ent p+ent q-ent w := by
  let G := glue la lb p q w
  have hle' (a : A) (b : B) : Real.negMulLog (X a b)≤ -X a b*Real.log (G a b)+(G a b-X a b) :=
    entropy_tangent_bound (hX a b) (glue_nonneg la lb p q w hp hq hw a b)
      (fun h=>(glue_pos_on_support la lb p q w hp hle X hX hrow hcol hs a b h).2.2.2.2)
  have hf (a : A) : (∑ b,G a b) - ∑ b,X a b=0 := by
    rw [show (∑ b,G a b)=p a from glue_row la lb p q w hp hle hre a,
      show (∑ b,X a b)=p a from hrow a,sub_self]
  have hsum : jointEnt X≤crossEnt X G := by
    unfold jointEnt crossEnt
    apply Finset.sum_le_sum
    intro a _
    calc
      _ ≤ ∑ b,(-X a b*Real.log (G a b)+(G a b-X a b)) :=
        Finset.sum_le_sum (fun b _=>hle' a b)
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hf,add_zero]
  exact hsum.trans (crossEnt_glue la lb p q w hp hle X hX hrow hcol hs).le

theorem glued_entropy_attained (la : A→C) (lb : B→C) (p : A→ℝ) (q : B→ℝ) (w : C→ℝ)
    (hp : ∀ a,0≤p a) (hq : ∀ b,0≤q b) (hw : ∀ c,0≤w c)
    (hle : ∀ c,band la p c=w c) (hre : ∀ c,band lb q c=w c) :
    jointEnt (glue la lb p q w)=ent p+ent q-ent w :=
  crossEnt_glue la lb p q w hp hle (glue la lb p q w) (glue_nonneg la lb p q w hp hq hw)
    (glue_row la lb p q w hp hle hre) (glue_col la lb p q w hq hle hre) (glue_support la lb p q w)

theorem exact_cut_label_coupling (la : A→C) (lb : B→C) (p : A→ℝ) (q : B→ℝ) (w : C→ℝ)
    (hp : ∀ a,0≤p a) (hq : ∀ b,0≤q b) (hw : ∀ c,0≤w c)
    (hle : ∀ c,band la p c=w c) (hre : ∀ c,band lb q c=w c) (hP : ∑ a,p a=1) :
    IsGreatest {e : ℝ | ∃ X : A→B→ℝ, (∀ a b,0≤X a b) ∧ (∑ a,∑ b,X a b)=1 ∧
        (∀ a,row X a=p a) ∧ (∀ b,col X b=q b) ∧
        (∀ a b,la a≠lb b→X a b=0) ∧ jointEnt X=e}
      (ent p+ent q-ent w) := by
  refine ⟨⟨glue la lb p q w,glue_nonneg la lb p q w hp hq hw,?_,
    glue_row la lb p q w hp hle hre,glue_col la lb p q w hq hle hre,
    glue_support la lb p q w,glued_entropy_attained la lb p q w hp hq hw hle hre⟩,?_⟩
  · have h (a : A) : (∑ b,glue la lb p q w a b)=p a := glue_row la lb p q w hp hle hre a
    simpa only [h] using hP
  · rintro e ⟨X,hX,_,hrow,hcol,hs,rfl⟩
    exact glued_entropy_upper la lb p q w hp hq hw hle hre X hX hrow hcol hs

#print axioms glue_row
#print axioms glue_col
#print axioms glued_entropy_upper
#print axioms glued_entropy_attained
#print axioms exact_cut_label_coupling
end
end MFS.OddWheelCutLabelEntropy
