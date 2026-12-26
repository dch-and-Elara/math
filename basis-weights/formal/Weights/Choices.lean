import Std

namespace Journal.Weights

universe u v w x

/-- One distinct copy of an element for each admissible label. -/
abbrev LabelledCopy {E : Type u} {G : Type v} (allowed : E → G → Prop) :=
  (e : E) × {g : G // allowed e g}

/-- Ordered basis slots, with any permitted choice at each slot. The matrix
    specialization uses the nonzero determinant predicate for `basis`. -/
def ChoiceValues {I : Type u} {E : Type v} {G : Type w} {S : Type x}
    (basis : (I → E) → Prop) (allowed : E → G → Prop) (total : (I → G) → S) : S → Prop :=
  fun s => ∃ b, basis b ∧ ∃ labels, (∀ i, allowed (b i) (labels i)) ∧ total labels = s

/-- Ordered bases with a single label per element. -/
def SingleValues {I : Type u} {E : Type v} {G : Type w} {S : Type x}
    (basis : (I → E) → Prop) (label : E → G) (total : (I → G) → S) : S → Prop :=
  fun s => ∃ b, basis b ∧ total (fun i => label (b i)) = s

theorem choiceValues_eq_singleValues_copies {I : Type u} {E : Type v} {G : Type w}
    {S : Type x} (basis : (I → E) → Prop) (allowed : E → G → Prop) (total : (I → G) → S) :
    ChoiceValues basis allowed total =
      SingleValues (fun b : I → LabelledCopy allowed => basis (fun i => (b i).1))
        (fun c => c.2.val) total := by
  funext s
  apply propext
  constructor
  · rintro ⟨b, hb, labels, hlabels, htotal⟩
    exact ⟨fun i => ⟨b i, labels i, hlabels i⟩, hb, htotal⟩
  · rintro ⟨b, hb, htotal⟩
    exact ⟨fun i => (b i).1, hb, fun i => (b i).2.val, fun i => (b i).2.property, htotal⟩

/-- Projecting the set of labels of each element commutes with forming basis values. -/
theorem choiceValues_image {I : Type u} {E : Type v} {G : Type w} {Q : Type x}
    (basis : (I → E) → Prop) (allowed : E → G → Prop) (q : G → Q)
    (total : (I → G) → G) (total' : (I → Q) → Q)
    (hmap : ∀ labels, total' (q ∘ labels) = q (total labels)) :
    ChoiceValues basis (fun e z => ∃ g, allowed e g ∧ q g = z) total' =
      fun z => ∃ s, ChoiceValues basis allowed total s ∧ q s = z := by
  classical
  funext z
  apply propext
  constructor
  · rintro ⟨b, hb, projected, hprojected, htotal⟩
    let labels := fun i => Classical.choose (hprojected i)
    have hallowed : ∀ i, allowed (b i) (labels i) :=
      fun i => (Classical.choose_spec (hprojected i)).1
    have heq : q ∘ labels = projected :=
      funext fun i => (Classical.choose_spec (hprojected i)).2
    exact ⟨total labels, ⟨b, hb, labels, hallowed, rfl⟩, (hmap labels).symm.trans (heq ▸ htotal)⟩
  · rintro ⟨s, ⟨b, hb, labels, hlabels, htotal⟩, hs⟩
    exact ⟨b, hb, q ∘ labels, fun i => ⟨labels i, hlabels i, rfl⟩,
      (hmap labels).trans ((congrArg q htotal).trans hs)⟩

/-- Transport a single-label family along a map preserving totals. -/
theorem singleValues_image {I : Type u} {E : Type v} {G : Type w} {Q : Type x}
    (basis : (I → E) → Prop) (label : E → G) (q : G → Q)
    (total : (I → G) → G) (total' : (I → Q) → Q)
    (hmap : ∀ labels, total' (q ∘ labels) = q (total labels)) :
    SingleValues basis (q ∘ label) total' =
      fun z => ∃ s, SingleValues basis label total s ∧ q s = z := by
  funext z
  apply propext
  constructor
  · rintro ⟨b, hb, htotal⟩
    exact ⟨total (label ∘ b), ⟨b, hb, rfl⟩, (hmap (label ∘ b)).symm.trans htotal⟩
  · rintro ⟨s, ⟨b, hb, htotal⟩, hs⟩
    exact ⟨b, hb, (hmap (label ∘ b)).trans ((congrArg q htotal).trans hs)⟩

end Journal.Weights

#print axioms Journal.Weights.choiceValues_eq_singleValues_copies
#print axioms Journal.Weights.choiceValues_image
#print axioms Journal.Weights.singleValues_image
