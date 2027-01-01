import Article.Corners

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

abbrev Vel (I : Type) := I→I→ℝ
def rev (X : Vel I) : Vel I := fun i j => X j i
def Flat (o : I) (X : Vel I) := (∀ j,X o j=0) ∧ ∀ i,X i o=0
def Parallel (K : Mat I) (X : Vel I) :=
  ∀ i j h l,(graph K).Adj (i,j) (h,l) → X i j=X h l
def Level (X : Vel I) := ∀ i h,(∑ j,X i j)=∑ j,X h j

def drift (K : Mat I) (X : Vel I) (i h : I) (k : ℕ) :=
  ∑ j, quot (K i) (K h) j ^ k * ((X i j:ℂ)-X h j)

def Null (q : ℕ) (K : Mat I) (X : Vel I) :=
  ∀ i h,i≠h → ∀ k : ℕ,0<k → k<q → drift K X i h k=0
def Tangent (q : ℕ) (o : I) (K : Mat I) (X : Vel I) :=
  Flat o X ∧ Null q K X ∧ Null q (tr K) (rev X)

def adjust (X : Vel I) (r c : I→ℝ) : Vel I := fun i j => X i j-r i-c j
def normalize (o : I) (X : Vel I) : Vel I := adjust X (fun i => X i o-X o o) (X o)
def avg (X : Vel I) (i : I) := (∑ j,X i j)/(Fintype.card I:ℝ)
def center (X : Vel I) : Vel I := adjust X (avg X) (avg (rev X))

variable {X : Vel I}

omit [Fintype I] in
theorem Parallel.flip (u : Parallel K X) : Parallel (tr K) (rev X) :=
  fun i j h l e => u j i l h (cross_tr e)

theorem Parallel.level (a : Seed q 2 o K) (b : Parallel K X) : Level X := by
  intro i h
  by_cases t : i=h
  · rw [t]
  obtain ⟨f,d⟩ := a.partners t
  rw [←Equiv.sum_comp f (X h)]
  exact sum_congr rfl fun j _ => b _ _ _ _ (d j)

omit [Fintype I] in
theorem normalize_flat (o : I) (X : Vel I) : Flat o (normalize o X) := by
  simp [Flat,normalize,adjust]

omit [Fintype I] in
theorem flat_adjust (r c : I→ℝ) (w : Flat o X) : normalize o (adjust X r c)=X := by
  ext i j
  simp only [normalize,adjust,w.1,w.2]
  ring

omit [Fintype I] in
theorem swap_adjust (X : Vel I) (r c : I→ℝ) :
    rev (adjust X r c) = adjust (rev X) c r := by ext;simp [rev,adjust];ring

theorem Null.changed (a : Rows q K) (h : Null q K X) (r c : I→ℝ) :
    Null q K (adjust X r c) := by
  intro i j d k l t
  have u := h i j d k l t
  have v := a i j d k l t
  calc
    _ = drift K X i j k- (sums K k i j)*((r i:ℂ)-r j) := by
      unfold drift sums
      rw [sum_mul,←sum_sub_distrib]
      apply sum_congr rfl;intro m _
      unfold adjust;push_cast;ring
    _ = 0 := by rw [u,v,zero_mul,sub_self]

theorem adjusted_level [Nonempty I] (X : Vel I) (c : I→ℝ) :
    Level (adjust X (avg X) c) := by
  have u : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  intro i h
  simp only [adjust,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,avg,mul_div_cancel₀ _ u,sub_self]

theorem centered [Nonempty I] (X : Vel I) : Level (center X) ∧ Level (rev (center X)) := by
  rw [center,swap_adjust]
  exact ⟨adjusted_level _ _,adjusted_level _ _⟩

end
end PhasePowers
