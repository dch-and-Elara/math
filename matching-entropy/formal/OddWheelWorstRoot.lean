import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Actual odd-wheel worst-root reduction, manuscript L18–22,
existing source UID a7b3c87468ad0d94c944. This does not prove the sharp
entropy coefficient, the interior proof, or any contraction step. -/
namespace MFS.OddWheelIndexedLaw
open Finset
open scoped BigOperators
noncomputable section

abbrev Vertex (r : ℕ) := Fin (2*r+1)
def zero (r : ℕ) : Vertex r := ⟨0, by omega⟩
def pred {r : ℕ} (i : Vertex r) : Vertex r :=
  ⟨if i.val=0 then 2*r else i.val-1, by split <;> omega⟩

private theorem pred_ne_self {r : ℕ} (hr : 1≤r) (i : Vertex r) : pred i≠i := by
  intro h
  have h' := congrArg Fin.val h
  change (if i.val = 0 then 2*r else i.val-1) = i.val at h'
  split at h' <;> omega

def bit (b : Bool) : ℤ := if b then 1 else 0

/-- A spoke is specified by its unique partner. Rim edge i joins i and
its cyclic successor, so at i the adjacent rim edges are pred i and i.
The integer identity is precisely incidence-one at each rim vertex. -/
structure Matching (r : ℕ) where
  partner : Vertex r
  rim : Vertex r → Bool
  cover : ∀ i : Vertex r,
    (if partner=i then (1:ℤ) else 0) + bit (rim (pred i)) + bit (rim i) = 1

private theorem alternating_eval {r : ℕ} (u : Vertex r → ℤ)
    (h : ∀ i, u i = -(u (pred i))) :
    ∀ j (hj : j<2*r+1), u ⟨j,hj⟩ = (-1:ℤ)^j * u (zero r) := by
  intro j
  induction j with
  | zero => intro hj; simp [zero]
  | succ j ih =>
    intro hj
    have hj' : j<2*r+1 := by omega
    have hp : pred (⟨j+1,hj⟩ : Vertex r) = ⟨j,hj'⟩ := by
      apply Fin.ext
      simp [pred]
    calc
      _ = -u ⟨j,hj'⟩ := by rw [h ⟨j+1,hj⟩,hp]
      _ = _ := by rw [ih hj',pow_succ]; ring

private theorem alternating_zero {r : ℕ} (u : Vertex r → ℤ)
    (h : ∀ i, u i = -(u (pred i))) : ∀ i, u i=0 := by
  have hl := alternating_eval u h (2*r) (by omega)
  have hp : pred (zero r) = ⟨2*r, by omega⟩ := by apply Fin.ext; simp [pred,zero]
  rw [pow_mul] at hl
  norm_num at hl
  have h₀ := h (zero r)
  rw [hp,hl] at h₀
  have hz : u (zero r)=0 := by omega
  intro i
  calc
    _ = (-1:ℤ)^i.val * u (zero r) := alternating_eval u h i.val i.isLt
    _ = 0 := by rw [hz,mul_zero]

/-- This is the actual odd-cycle reason that left/right cannot vary within
a spoke-partner label; the labels are not assumed to determine a match. -/
theorem rim_eq_of_partner_eq {r : ℕ} {m m' : Matching r}
    (h : m.partner=m'.partner) : m.rim=m'.rim := by
  let u : Vertex r → ℤ := fun i => bit (m.rim i)-bit (m'.rim i)
  have hu (i) : u i = -(u (pred i)) := by
    have h1 := m.cover i
    have h2 := m'.cover i
    rw [h] at h1
    dsimp [u]
    omega
  have hz := alternating_zero u hu
  funext i
  have hi := hz i
  dsimp only [u] at hi
  cases a : m.rim i <;> cases b : m'.rim i <;> simp_all [bit]

private theorem rim_cases {r} (m : Matching r) (k : Vertex r) :
    (m.rim (pred k)=true → m.partner≠k) ∧
    (m.rim k=true ↔ m.partner≠k ∧ m.rim (pred k)≠true) := by
  have h := m.cover k
  by_cases hk : m.partner=k <;>
    cases a : m.rim (pred k) <;> cases b : m.rim k <;> simp_all [bit]

structure Law (r : ℕ) (Ω : Type) [Fintype Ω] where
  sample : Ω → Matching r
  weight : Ω → ℝ
  nonneg : ∀ t, 0≤weight t
  mass : ∑ t,weight t=1

def spoke {r : ℕ} {Ω : Type} [Fintype Ω] (P : Law r Ω) (i : Vertex r) : ℝ :=
  ∑ t, if (P.sample t).partner=i then P.weight t else 0
def rimMass {r : ℕ} {Ω : Type} [Fintype Ω] (P : Law r Ω) (i : Vertex r) : ℝ :=
  ∑ t, if (P.sample t).rim i=true then P.weight t else 0

def b (x : ℝ) : ℝ := Real.negMulLog (1-x)
@[simp] theorem b_zero : b 0=0 := by simp [b,Real.negMulLog]

private theorem b_along {u v : ℝ} (hu : 0≤u) (huv : u≤v) (hv : v≤1) (hp : 0<v) :
    (u/v)*b v≤b u := by
  have ha : 0≤u/v := div_nonneg hu hp.le
  have hb : 0≤1-u/v := sub_nonneg.mpr ((div_le_one hp).mpr huv)
  have hc := Real.concaveOn_negMulLog.2
    (show (1-v:ℝ) ∈ Set.Ici 0 by exact sub_nonneg.mpr hv)
    (show (1:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr zero_le_one)
    ha hb (by ring : u/v+(1-u/v)=1)
  have he : (u/v)*(1-v)+(1-u/v)*1=1-u := by
    field_simp
    ring
  simp only [smul_eq_mul] at hc
  rw [he] at hc
  simpa [b,Real.negMulLog] using hc

private theorem b_sum_le {ι : Type} (S : Finset ι) (x : ι→ℝ)
    (hn : ∀ i∈S,0≤x i) (ht : (∑i∈S,x i)≤1) : b (∑i∈S,x i)≤∑i∈S,b (x i) := by
  let T := ∑ i∈S,x i
  have hnT : 0≤T := Finset.sum_nonneg hn
  by_cases hz : T=0
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz
    change b T≤_
    rw [hz,b_zero]
    exact le_of_eq (Finset.sum_eq_zero (fun i hi => by rw [hall i hi,b_zero])).symm
  · have hp : 0<T := lt_of_le_of_ne hnT (Ne.symm hz)
    have hm (i) (hi : i∈S) : x i ≤ T := Finset.single_le_sum hn hi
    have hh := Finset.sum_le_sum fun i hi => b_along (hn i hi) (hm i hi) ht hp
    rw [← Finset.sum_mul, ← Finset.sum_div] at hh
    change T/T*b T≤_ at hh
    rwa [div_self hz,one_mul] at hh

private theorem grouped_spoke {r} {Ω : Type} [Fintype Ω] (P : Law r Ω)
    (S : Finset (Vertex r)) :
    (∑ i∈S,spoke P i) = ∑ t,if (P.sample t).partner∈S then P.weight t else 0 := by
  unfold spoke
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_ite_eq S (P.sample t).partner (fun _ => P.weight t)

private theorem spoke_nonneg {r} {Ω : Type} [Fintype Ω] (P : Law r Ω) (i : Vertex r) :
    0≤spoke P i := Finset.sum_nonneg fun t _ => by split <;> simp [P.nonneg]

private theorem spoke_subset_mass {r} {Ω : Type} [Fintype Ω] (P : Law r Ω)
    (S : Finset (Vertex r)) : (∑i∈S,spoke P i)≤1 := by
  rw [← P.mass]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => spoke_nonneg P i)).trans_eq (by rw [grouped_spoke]; simp)

def Whub {r} {Ω : Type} [Fintype Ω] (P : Law r Ω) : ℝ :=
  ∑ i,b (rimMass P i)
def Wrim {r} {Ω : Type} [Fintype Ω] (P : Law r Ω) (k : Vertex r) : ℝ :=
  (∑ i∈Finset.univ.erase k,b (spoke P i)) +
    ∑ i∈(Finset.univ.erase k).erase (pred k),b (rimMass P i)

theorem root_star_difference {r} {Ω : Type} [Fintype Ω] (hr : 1≤r)
    (P : Law r Ω) (k : Vertex r) :
    Wrim P k-Whub P =
      (∑ i∈Finset.univ.erase k,b (spoke P i))-b (rimMass P (pred k))-b (rimMass P k) := by
  have hn : pred k∈(Finset.univ : Finset (Vertex r)).erase k := by
    simp [pred_ne_self hr]
  have h1 := Finset.sum_erase_add (Finset.univ.erase k) (fun i => b (rimMass P i)) hn
  have h2 := Finset.sum_erase_add Finset.univ (fun i => b (rimMass P i)) (Finset.mem_univ k)
  unfold Whub Wrim
  linarith only [h1,h2]

theorem hub_root_is_worst {r} {Ω : Type} [Fintype Ω] (hr : 1≤r)
    (P : Law r Ω) (k : Vertex r) : Whub P≤Wrim P k := by
  classical
  let U : Finset (Vertex r) := Finset.univ.erase k
  let A := U.filter fun i => ∃ t : Ω, (P.sample t).partner=i ∧ (P.sample t).rim (pred k)=true
  let B := U\A
  have hA : A⊆U := Finset.filter_subset _ _
  have hmemA (t : Ω) : (P.sample t).partner∈A ↔ (P.sample t).rim (pred k)=true := by
    constructor
    · intro ht
      obtain ⟨_,w,hw,he⟩ := Finset.mem_filter.mp ht
      rw [← rim_eq_of_partner_eq hw]
      exact he
    · intro he
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨(rim_cases (P.sample t) k).1 he,Finset.mem_univ _⟩,t,rfl,he⟩
  have hmemB (t : Ω) : (P.sample t).partner∈B ↔ (P.sample t).rim k=true := by
    change (P.sample t).partner∈U\A ↔ _
    rw [Finset.mem_sdiff,hmemA]
    simpa [U] using ((rim_cases (P.sample t) k).2).symm
  have hxA : (∑ i∈A,spoke P i)=rimMass P (pred k) := by
    rw [grouped_spoke]
    simp only [rimMass,hmemA]
  have hxB : (∑ i∈B,spoke P i)=rimMass P k := by
    rw [grouped_spoke]
    simp only [rimMass,hmemB]
  have h1 := b_sum_le A (spoke P) (fun i _ => spoke_nonneg P i) (spoke_subset_mass P A)
  have h2 := b_sum_le B (spoke P) (fun i _ => spoke_nonneg P i) (spoke_subset_mass P B)
  rw [hxA] at h1
  rw [hxB] at h2
  have h3 : (∑i∈B,b (spoke P i)) + (∑i∈A,b (spoke P i)) = ∑i∈U,b (spoke P i) :=
    Finset.sum_sdiff hA
  have h4 := root_star_difference hr P k
  change Wrim P k-Whub P = (∑i∈U,b (spoke P i))-b (rimMass P (pred k))-b (rimMass P k) at h4
  linarith only [h1,h2,h3,h4]

def K0 : ℝ := Real.log 3/(2*Real.log (3/2))
theorem hub_bound_suffices_at_K0 {r} {Ω : Type} [Fintype Ω] (hr : 1≤r)
    (P : Law r Ω) (k : Vertex r) (D : ℝ) (h : D≤K0*Whub P) : D≤K0*Wrim P k := by
  have hK : 0≤K0 := div_nonneg (Real.log_nonneg (by norm_num)) (by
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  exact h.trans (mul_le_mul_of_nonneg_left (hub_root_is_worst hr P k) hK)

#print axioms rim_eq_of_partner_eq
#print axioms root_star_difference
#print axioms hub_root_is_worst
#print axioms hub_bound_suffices_at_K0
end
end MFS.OddWheelIndexedLaw
