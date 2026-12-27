import Elongation.Main
import Common.RepresentElongation

open Journal.Blocks Journal.Forests.Representation

namespace Seven.Elongation
open scoped Classical
variable {k t a b m : ℕ}

abbrev Family (E : Type) := (E → Prop) → Prop

def partitioned {E : Type} (P : Family E) (m : ℕ) : Prop :=
  ∃ f : E → Fin m, ∀ c, P (fun z => c = f z)

def cost {E : Type} (P : Family E) (c : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → E → Prop) (w : I → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, P (p i)) ∧
    (∀ z, 1 ≤ ∑ i, (if p i z then w i else 0)) ∧ ∑ i, w i = c

def simple {E : Type} (P : Family E) : Prop :=
  ∀ X : Finset E, X.card ≤ 2 → P (· ∈ X)

def familyOf {E V : Type} [AddCommGroup V] [Module ℚ V] (v : E → V) : Family E :=
  fun s => LinearIndepOn ℚ v {z | s z}

def alone (k t : ℕ) (ν : Counts → ℕ) (d : ℕ) : Family (Ground k t) :=
  fun s => sumFin (fun i => ν (count s i)) ≤ d

theorem fibre_count (f : Ground k t → Fin m) (c : Fin m) (i : Fin t) :
    count (fun z => c = f z) i = colourCounts (fun x => f (i,x)) c := by
  funext e
  rw [count,colourCounts,sumFin_eq]
  apply Finset.sum_congr rfl
  intro j _
  unfold indicator
  congr 1

theorem alone_iff (ν : Counts → ℕ) (d : ℕ) :
    partitioned (alone k t ν d) = Only k t d ν := by
  funext m
  apply propext
  unfold partitioned alone Only Fits
  simp only [fibre_count]
  exact ⟨fun ⟨f,h⟩ => ⟨fun i x => f (i,x),h⟩,fun ⟨f,h⟩ => ⟨fun z => f z.1 z.2,h⟩⟩

theorem both_iff : partitioned (valid (k:=k) (t:=t) a b) = Joint k t a b := by
  funext m
  apply propext
  unfold partitioned valid Joint Fits
  simp only [fibre_count,forall_and]
  exact ⟨fun ⟨f,h⟩ => ⟨fun i x => f (i,x),h⟩,fun ⟨f,h⟩ => ⟨fun z => f z.1 z.2,h⟩⟩

theorem realize {v : Ground k t → Fin t → Vertex → ℚ} {ν : Counts → ℕ} {d : ℕ}
    (hd : 1 ≤ d) (h : RepresentsBudget v ν d) :
    ∃ rows : Ground k t → Fin d → ℚ,
      familyOf (fun z => (v z, rows z)) = alone k t ν d ∧ simple (alone k t ν d) := by
  obtain ⟨r,_,he,hs⟩ := h
  have eq : familyOf (fun z => (v z,r z)) = alone k t ν d := funext fun s => propext (he s)
  exact ⟨r,eq,by rw [← eq]; exact hs hd⟩

/-- The actual rational column families, their common colouring problem with
empty classes allowed, and the minimum over all real fractional covers. -/
theorem theorem7 (hk : 2 ≤ k) (ht : 0 < t) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ (r : Ground k t → Fin a → ℚ) (s : Ground k t → Fin b → ℚ),
      let P := familyOf (fun z => (graphicSum k t z,r z))
      let Q := familyOf (fun z => (matchingSum k t z,s z))
      let U : Family (Ground k t) := fun u => P u ∧ Q u
      let q : ℝ := (↑(3*k*t) : ℝ) / min (3*k*t : ℕ) (3*t+min a b)
      simple P ∧ simple Q ∧ cost U q ∧ (∀ c, cost U c → q ≤ c) ∧
      (partitioned U k ↔ t ≤ k*a + k*b/2) ∧
      (k*a + k*b/2 < t → Opt (partitioned U) (k+1) ∧
        Opt (partitioned P) k ∧ Opt (partitioned Q) k) := by
  obtain ⟨r,hg,hgs⟩ := realize ha (graphic_elongation_representation k t a)
  obtain ⟨s,hh,hhs⟩ := realize hb (matching_elongation_representation k t b)
  refine ⟨r,s,?_⟩
  dsimp only
  rw [hg,hh,alone_iff,alone_iff]
  have hv : (fun u => alone k t gNullity a u ∧ alone k t hNullity b u) = valid a b := rfl
  rw [hv,both_iff]
  obtain ⟨⟨hc,hl⟩,he,hi⟩ := theorem7_numbers (a:=a) (b:=b) hk ht
  exact ⟨hgs,hhs,hc,hl,he,hi⟩

#print axioms theorem7
end Seven.Elongation
