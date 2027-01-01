import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.Instances.Real.Lemmas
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
namespace MFS.OddWheelWorstRoot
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

/-! Whole original coordinate row L11–15, UID 01859e22b2477fba11bf.
The unchanged previous odd-cycle incidence/uniqueness prefix ends above.
Here every spoke partner really occurs and the matching-law fiber is literal. -/
namespace Coordinates

def offset {r : ℕ} (j i : Vertex r) : ℕ :=
  if j.val ≤ i.val then i.val-j.val else i.val+(2*r+1)-j.val

@[simp] private theorem offset_self {r : ℕ} (j : Vertex r) : offset j j=0 := by
  simp [offset]

private theorem offset_pred_self {r : ℕ} (j : Vertex r) : offset j (pred j)=2*r := by
  have hj := j.isLt
  unfold pred offset
  dsimp
  split <;> split <;> omega

private theorem offset_succ {r : ℕ} (j i : Vertex r) (hne : j≠i) :
    offset j i=offset j (pred i)+1 := by
  have hj := j.isLt
  have hi := i.isLt
  have hd : j.val≠i.val := fun h => hne (Fin.ext h)
  unfold offset pred
  dsimp
  split <;> split <;> split <;> omega

def canonicalRim {r : ℕ} (j i : Vertex r) : Bool :=
  decide (offset j i % 2=1)

/-- Once the spoke joins j, take alternating edges on the remaining path.
Its rim bit is exactly the odd offset in cyclic order from j. -/
def canonical {r : ℕ} (j : Vertex r) : Matching r where
  partner := j
  rim := canonicalRim j
  cover := by
    intro i
    by_cases h : j=i
    · subst i
      simp [canonicalRim,bit,offset_pred_self]
    · have hstep := offset_succ j i h
      by_cases he : offset j (pred i) % 2=1
      · have hn : offset j i % 2≠1 := by omega
        simp [h,canonicalRim,bit,he,hn]
      · have hy : offset j i % 2=1 := by omega
        simp [h,canonicalRim,bit,he,hy]

@[simp] theorem partner_canonical {r : ℕ} (j : Vertex r) : (canonical j).partner=j := rfl

private theorem matching_eq_of_same_partner {r : ℕ} {M N : Matching r}
    (h : M.partner=N.partner) : M=N := by
  have hr := rim_eq_of_partner_eq h
  cases M
  cases N
  cases h
  cases hr
  rfl

theorem each_partner_unique_matching {r : ℕ} (j : Vertex r) :
    ∃! M : Matching r, M.partner=j := by
  refine ⟨canonical j,rfl,?_⟩
  intro N h
  exact matching_eq_of_same_partner h

def matchingEquiv (r : ℕ) : Matching r ≃ Vertex r :=
  ⟨Matching.partner,canonical,(fun _ => matching_eq_of_same_partner rfl),fun _ => rfl⟩

noncomputable instance matchingFiniteType (r : ℕ) : Fintype (Matching r) :=
  Fintype.ofEquiv (Vertex r) (matchingEquiv r).symm

theorem sum_through_partner {r : ℕ} {α : Type} [AddCommMonoid α] (g : Matching r→α) :
    (∑ m,g m)=∑ j,g (canonical j) :=
  ((matchingEquiv r).symm.sum_comp g).symm

def next {r : ℕ} (i : Vertex r) : Vertex r :=
  ⟨if i.val=2*r then 0 else i.val+1, by have hi := i.isLt; split <;> omega⟩

private def predPerm (r : ℕ) : Vertex r ≃ Vertex r where
  toFun := pred
  invFun := next
  left_inv i := by
    apply Fin.ext
    have hi := i.isLt
    unfold pred next
    dsimp
    split <;> split <;> omega
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    unfold pred next
    dsimp
    split <;> split <;> omega

/-- A genuine law on perfect matchings themselves, not on an arbitrary
auxiliary sample space whose duplicate preimages could add entropy. -/
structure Law (r : ℕ) where
  weight : Matching r → ℝ
  nonneg : ∀ m,0≤weight m
  total : ∑ m,weight m=1

def spoke {r : ℕ} (P : Law r) (i : Vertex r) : ℝ :=
  ∑ m, if m.partner=i then P.weight m else 0
def rimMass {r : ℕ} (P : Law r) (i : Vertex r) : ℝ :=
  ∑ m, if m.rim i=true then P.weight m else 0

theorem spoke_weight {r : ℕ} (P : Law r) (i : Vertex r) : spoke P i=P.weight (canonical i) := by
  unfold spoke
  rw [sum_through_partner]
  simp only [partner_canonical,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem law_weights_determined_by_spokes {r : ℕ} (P Q : Law r)
    (h : ∀ i,spoke P i=spoke Q i) : P.weight=Q.weight := by
  funext m
  have h' := h m.partner
  rw [spoke_weight,spoke_weight] at h'
  have hm : canonical m.partner=m := matching_eq_of_same_partner rfl
  simpa only [hm] using h'

private theorem sum_spoke {r : ℕ} (P : Law r) : ∑ i,spoke P i=1 := by
  simp only [spoke_weight]
  rw [← sum_through_partner]
  exact P.total

theorem law_for_every_spoke_vector {r : ℕ} (p : Vertex r→ℝ)
    (hn : ∀ i,0≤p i) (hm : ∑ i,p i=1) : ∃ P : Law r, ∀ i,spoke P i=p i := by
  let P : Law r := {
    weight := fun m=>p m.partner
    nonneg := fun m=>hn m.partner
    total := by rw [sum_through_partner]; simpa only [partner_canonical] using hm }
  exact ⟨P,fun i=>by rw [spoke_weight]; simp [P]⟩

private theorem local_weighted_cover {r : ℕ} (P : Law r) (m : Matching r) (i : Vertex r) :
    (if m.partner=i then P.weight m else 0) +
      (if m.rim (pred i)=true then P.weight m else 0) +
      (if m.rim i=true then P.weight m else 0)=P.weight m := by
  have h := m.cover i
  by_cases hp : m.partner=i <;> cases l : m.rim (pred i) <;> cases q : m.rim i <;> simp_all [bit]

private theorem cover_masses {r : ℕ} (P : Law r) (i : Vertex r) :
    spoke P i+rimMass P (pred i)+rimMass P i=1 := by
  unfold spoke rimMass
  rw [← P.total, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _=>local_weighted_cover P m i

theorem spoke_from_rim {r : ℕ} (P : Law r) (i : Vertex r) :
    spoke P i=1-rimMass P (pred i)-rimMass P i := by linarith only [cover_masses P i]

theorem total_rim_mass {r : ℕ} (P : Law r) : ∑ i,rimMass P i=(r:ℝ) := by
  have ht : (∑ i : Vertex r,(spoke P i+rimMass P (pred i)+rimMass P i)) =
      ∑ _i : Vertex r,(1:ℝ) := Finset.sum_congr rfl fun i _=>cover_masses P i
  have hp : (∑ i,rimMass P (pred i))=∑ i,rimMass P i := (predPerm r).sum_comp _
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_spoke,hp] at ht
  simp at ht
  linarith only [ht]


/-! Whole original L16: actual affine rim↔spoke chart, full simplex
realized, open positive-spoke locus, and all actual rim marginals interior.
Signed weights are used only to give the linear inverse on the affine
hyperplanes, not as probability laws. -/
namespace AffineChart

abbrev Vect (r : ℕ) := Vertex r → ℝ
abbrev Plane (r : ℕ) (c : ℝ) := {x : Vect r // (∑ i,x i)=c}

def linearRimToSpoke (r : ℕ) : Vect r →ₗ[ℝ] Vect r where
  toFun := fun x i=>-x (pred i)-x i
  map_add' x y := by
    funext i
    change -(x (pred i)+y (pred i))-(x i+y i)=(-x (pred i)-x i)+(-y (pred i)-y i)
    ring
  map_smul' s x := by
    funext i
    change -(s*x (pred i))-(s*x i)=s*(-x (pred i)-x i)
    ring

def rimToSpoke (r : ℕ) : Vect r →ᵃ[ℝ] Vect r where
  toFun := fun x i=>1-x (pred i)-x i
  linear := linearRimToSpoke r
  map_vadd' p v := by
    funext i
    change 1-(v (pred i)+p (pred i))-(v i+p i)=(-v (pred i)-v i)+(1-p (pred i)-p i)
    ring

@[simp] theorem rimToSpoke_apply {r : ℕ} (x : Vect r) (i : Vertex r) :
    rimToSpoke r x i=1-x (pred i)-x i := rfl

def signedRim {r : ℕ} (p : Vect r) (i : Vertex r) : ℝ :=
  ∑ j, if canonicalRim j i=true then p j else 0

def signedRimLinear (r : ℕ) : Vect r →ₗ[ℝ] Vect r where
  toFun := signedRim
  map_add' p q := by
    funext i
    change signedRim (p+q) i=signedRim p i+signedRim q i
    unfold signedRim
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _=>by split <;> simp
  map_smul' c p := by
    funext i
    change signedRim (c • p) i=c*signedRim p i
    unfold signedRim
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _=>by split <;> simp [smul_eq_mul]

private theorem signed_law_cover {r : ℕ} (p : Vect r) (i j : Vertex r) :
    (if j=i then p j else 0) +
      (if canonicalRim j (pred i)=true then p j else 0) +
      (if canonicalRim j i=true then p j else 0)=p j := by
  have h := (canonical j).cover i
  change (if j=i then (1:ℤ) else 0) + bit (canonicalRim j (pred i)) +
    bit (canonicalRim j i)=1 at h
  by_cases hp : j=i <;> cases l : canonicalRim j (pred i) <;>
    cases q : canonicalRim j i <;> simp_all [bit]

private theorem signed_cover_masses {r : ℕ} (p : Plane r 1) (i : Vertex r) :
    p.val i+signedRim p.val (pred i)+signedRim p.val i=1 := by
  have hp : (∑j : Vertex r, if j=i then p.val j else 0)=p.val i := by
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  calc
    _ = ∑ j, ((if j=i then p.val j else 0) +
      (if canonicalRim j (pred i)=true then p.val j else 0) +
      (if canonicalRim j i=true then p.val j else 0)) := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hp]
        rfl
    _ = ∑ j,p.val j := Finset.sum_congr rfl fun j _ => signed_law_cover p.val i j
    _ = 1 := p.property

private theorem sum_signed_rim {r : ℕ} (p : Plane r 1) :
    ∑ i,signedRim p.val i=(r:ℝ) := by
  have ht : (∑ i : Vertex r,(p.val i+signedRim p.val (pred i)+signedRim p.val i)) =
      ∑ _i : Vertex r,(1:ℝ) := Finset.sum_congr rfl fun i _ => signed_cover_masses p i
  have hp : (∑ i,signedRim p.val (pred i))=∑ i,signedRim p.val i :=
    (predPerm r).sum_comp _
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,p.property,hp] at ht
  simp at ht
  linarith only [ht]

private theorem sum_rim_to_spoke {r : ℕ} (x : Plane r r) : ∑i,rimToSpoke r x.val i=1 := by
  have hp : (∑ i,x.val (pred i))=∑ i,x.val i := (predPerm r).sum_comp _
  simp only [rimToSpoke_apply,Finset.sum_sub_distrib,hp,x.property]
  simp
  ring

private theorem real_alt_eval {r : ℕ} (u : Vect r) (h : ∀ i,u i = -u (pred i)) :
    ∀ j (hj : j<2*r+1), u ⟨j,hj⟩=(-1:ℝ)^j*u (zero r) := by
  intro j
  induction j with
  | zero => intro hj; simp [zero]
  | succ j ih =>
    intro hj
    have hj' : j<2*r+1 := by omega
    have hp : pred (⟨j+1,hj⟩ : Vertex r)=⟨j,hj'⟩ := by
      apply Fin.ext
      simp [pred]
    calc
      _ = -u ⟨j,hj'⟩ := by rw [h ⟨j+1,hj⟩,hp]
      _ = _ := by rw [ih hj',pow_succ]; ring

private theorem real_alt_zero {r : ℕ} (u : Vect r) (h : ∀ i,u i = -u (pred i)) :
    ∀ i,u i=0 := by
  have hl := real_alt_eval u h (2*r) (by omega)
  have hp : pred (zero r)=⟨2*r,by omega⟩ := by apply Fin.ext; simp [pred,zero]
  rw [pow_mul] at hl
  norm_num at hl
  have h₀ := h (zero r)
  rw [hp,hl] at h₀
  have hzero : u (zero r)=0 := by linarith only [h₀]
  intro i
  calc
    _ = (-1:ℝ)^i.val*u (zero r) := real_alt_eval u h i.val i.isLt
    _ = 0 := by rw [hzero,mul_zero]

theorem rimMap_injective (r : ℕ) : Function.Injective (rimToSpoke r) := by
  intro x y h
  have hh (i : Vertex r) : (x-y) i = -(x-y) (pred i) := by
    have e := congrFun h i
    simp only [rimToSpoke_apply] at e
    change x i-y i=-(x (pred i)-y (pred i))
    linarith only [e]
  funext i
  exact sub_eq_zero.mp (real_alt_zero (x-y) hh i)

def rimSpokeEquiv (r : ℕ) : Plane r r ≃ Plane r 1 where
  toFun x := ⟨rimToSpoke r x.val,sum_rim_to_spoke x⟩
  invFun p := ⟨signedRim p.val,sum_signed_rim p⟩
  left_inv x := by
    apply Subtype.ext
    apply rimMap_injective r
    funext i
    exact (by
      have h := signed_cover_masses (⟨rimToSpoke r x.val,sum_rim_to_spoke x⟩ : Plane r 1) i
      change rimToSpoke r x.val i+
        signedRim (rimToSpoke r x.val) (pred i)+signedRim (rimToSpoke r x.val) i=1 at h
      change 1-signedRim (rimToSpoke r x.val) (pred i)-signedRim (rimToSpoke r x.val) i =
        rimToSpoke r x.val i
      linarith only [h])
  right_inv p := by
    apply Subtype.ext
    funext i
    have h := signed_cover_masses p i
    change 1-signedRim p.val (pred i)-signedRim p.val i=p.val i
    linarith only [h]

theorem precise_affine_inverse (r : ℕ) :
    ∀ (x : Plane r r) (p : Plane r 1),
      (rimSpokeEquiv r x).val=rimToSpoke r x.val ∧
        ((rimSpokeEquiv r).symm p).val=signedRimLinear r p.val :=
  fun _ _=>⟨rfl,rfl⟩

def PositiveSpokes (r : ℕ) : Set (Plane r r) :=
  {x | ∀ i : Vertex r, 0<rimToSpoke r x.val i}

theorem positive_spoke_locus_open (r : ℕ) : IsOpen (PositiveSpokes r) := by
  have he : PositiveSpokes r =
      ⋂ i : Vertex r, (fun x : Plane r r=>rimToSpoke r x.val i) ⁻¹' Set.Ioi 0 := by
    ext x
    simp [PositiveSpokes]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_Ioi.preimage
  simp only [rimToSpoke_apply]
  exact (continuous_const.sub ((continuous_apply (pred i)).comp continuous_subtype_val)).sub
    ((continuous_apply i).comp continuous_subtype_val)

private theorem offset_pred_to_self {r : ℕ} (hr : 1≤r) (i : Vertex r) :
    offset (pred i) i=1 := by
  have hi := i.isLt
  unfold offset pred
  dsimp
  split <;> split <;> omega

private theorem signedRim_positive_and_lt_one {r : ℕ} (hr : 1≤r) (p : Plane r 1)
    (h : ∀ j,0<p.val j) (i : Vertex r) :
    0<signedRim p.val i ∧ signedRim p.val i<1 := by
  have hu : canonicalRim (pred i) i=true := by simp [canonicalRim,offset_pred_to_self hr]
  have hn : canonicalRim i i=false := by simp [canonicalRim]
  have ha := Finset.single_le_sum
    (s:=Finset.univ) (f:=fun j : Vertex r => if canonicalRim j i=true then p.val j else 0)
    (fun j _ => by
      change 0 ≤ (if canonicalRim j i=true then p.val j else 0)
      split
      · exact (h j).le
      · exact le_rfl) (Finset.mem_univ (pred i))
  have hp : p.val (pred i)≤signedRim p.val i := by simpa [signedRim,hu] using ha
  have hq : signedRim p.val i + p.val i≤1 := by
    have he : p.val i=(∑j : Vertex r,if j=i then p.val j else 0) := by
      simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    calc
      _ = ∑ j, ((if canonicalRim j i=true then p.val j else 0) +
          (if j=i then p.val j else 0)) := by rw [Finset.sum_add_distrib,← he]; rfl
      _ ≤ ∑ j,p.val j := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j=i
        · subst j
          simp [hn]
        · by_cases ht : canonicalRim j i=true
          · simp [hj,ht]
          · simp [hj,ht,(h j).le]
      _ = 1 := p.property
  exact ⟨(h (pred i)).trans_le hp,lt_of_lt_of_le (lt_add_of_pos_right _ (h i)) hq⟩

theorem all_rim_coordinates_interior {r : ℕ} (hr : 1≤r) {x : Plane r r}
    (hx : x∈PositiveSpokes r) : ∀ i,0<x.val i ∧ x.val i<1 := by
  have he : signedRim (rimToSpoke r x.val)=x.val :=
    congrArg Subtype.val ((rimSpokeEquiv r).left_inv x)
  have hp (i : Vertex r) : 0<(rimSpokeEquiv r x).val i := hx i
  intro i
  rw [← he]
  exact signedRim_positive_and_lt_one hr (rimSpokeEquiv r x) hp i

theorem original_L16 {r : ℕ} (hr : 1≤r) :
    (∀ (x : Plane r r) (p : Plane r 1),
      (rimSpokeEquiv r x).val=rimToSpoke r x.val ∧
      ((rimSpokeEquiv r).symm p).val=signedRimLinear r p.val) ∧
    (∀p : Vect r,(∀i,0≤p i) → (∑i,p i)=1 → ∃ P : Law r,∀ i,spoke P i=p i) ∧
    IsOpen (PositiveSpokes r) ∧
    (∀ x∈PositiveSpokes r,∀ i,0<x.val i ∧ x.val i<1) :=
  ⟨precise_affine_inverse r,law_for_every_spoke_vector,positive_spoke_locus_open r,
    fun _ hx=>all_rim_coordinates_interior hr hx⟩

#print axioms precise_affine_inverse
#print axioms positive_spoke_locus_open
#print axioms all_rim_coordinates_interior
#print axioms original_L16
end AffineChart
end Coordinates
end
end MFS.OddWheelWorstRoot
