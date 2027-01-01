import Article.Dimension

namespace PhasePowers
open Finset
open scoped BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

end
section

abbrev ArrayZ (q : ℕ) (I : Type) := I→I→ZMod q
variable {q : ℕ} {I : Type}
variable [NeZero q] [Fintype I] [DecidableEq I]

def balancedZ (m : ℕ) (s : Finset I) (A : ArrayZ q I) (i j : I) :=
  ∀ b : ZMod q, (s.filter fun x => A i x-A j x=b).card=m
def seedZ (m : ℕ) (o : I) (A : ArrayZ q I) :=
  (∀ j,A o j=0) ∧ (∀ i,A i o=0) ∧ ∀ i h,i≠h → balancedZ m univ A i h
def rectZ (o : I) (A : ArrayZ q I) (R S : Finset I) :=
  R.card=q ∧ S.card=q ∧ o∉R ∧ o∉S ∧ ∀ i∈R,∀ h,h∉R → balancedZ 1 S A i h
def graphZ (A : ArrayZ q I) : SimpleGraph (I×I) where
  Adj u v := u.1≠v.1 ∧ u.2≠v.2 ∧ A u.1 u.2+A v.1 v.2=A u.1 v.2+A v.1 u.2
  symm := ⟨fun u v h => ⟨h.1.symm,h.2.1.symm,by rw [add_comm _ (A u.1 u.2),h.2.2,add_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (A : ArrayZ q I) : DecidableRel (graphZ A).Adj := fun i j => by
  unfold graphZ;dsimp;infer_instance
def componentsZ (A : ArrayZ q I) := Fintype.card (graphZ A).ConnectedComponent

instance (A : ArrayZ q I) (i j : I) (m : ℕ) (s : Finset I) : Decidable (balancedZ m s A i j) := by
  unfold balancedZ;infer_instance
instance (A : ArrayZ q I) (m : ℕ) (o : I) : Decidable (seedZ m o A) := by
  unfold seedZ;infer_instance
instance (A : ArrayZ q I) (o : I) (R S : Finset I) : Decidable (rectZ o A R S) := by
  unfold rectZ;infer_instance

def passesZ (o : I) (A : ArrayZ q I) : Bool :=
  decide (componentsZ A=1 ∨ (componentsZ A=2 ∧ ∃ R S,rectZ o A R S))
def allZ (q : ℕ) [NeZero q] (o : I) : Bool :=
  decide (∀ A : ArrayZ q I,seedZ 2 o A → passesZ o A=true)

def existsZ (q : ℕ) [NeZero q] (o : I) : Bool :=
  decide (∃ A : ArrayZ q I,seedZ 2 o A)
end
noncomputable section
open scoped Classical
variable {q : ℕ} {I : Type} [NeZero q]

def chars (A : ArrayZ q I) : Mat I := fun i j => ZMod.stdAddChar (A i j)
theorem nth (a : ZMod q) : ZMod.stdAddChar a ^q=1 := by
  rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]

theorem root_code (z : ℂ) (h : z^q=1) : ∃ a : ZMod q,ZMod.stdAddChar a=z := by
  have p := Nat.pos_of_ne_zero (NeZero.ne q)
  have e : (univ : Finset (ZMod q)).image (fun x => ZMod.stdAddChar x)=roots q := by
    apply eq_of_subset_of_card_le
    · intro w r
      obtain ⟨a,_,rfl⟩ := mem_image.mp r
      exact (root_iff p).mpr (nth _)
    rw [card_image_iff.mpr ZMod.injective_stdAddChar.injOn,card_univ,root_count p,ZMod.card]
  have g := (root_iff p).mpr h
  rw [←e] at g
  obtain ⟨i,_,d⟩ := mem_image.mp g
  exact ⟨i,d⟩

theorem integer_count (A : ArrayZ q I) (m : ℕ) (S : Finset I) (i h) :
    Uniform q m S (quot (chars A i) (chars A h)) ↔ balancedZ m S A i h := by
  have e (b : ZMod q) : S.filter (fun j => quot (chars A i) (chars A h) j=ZMod.stdAddChar b)=
      S.filter (fun j => A i j-A h j=b) := by
    simp only [quot,chars,←AddChar.map_sub_eq_div,ZMod.injective_stdAddChar.eq_iff]
  constructor
  · intro r b;rw [←e];exact r.2 _ (nth b)
  intro r
  refine ⟨fun j _ => quot_root (fun i => nth (A _ i)) (fun i => nth (A _ i)) j,?_⟩
  intro z a;obtain ⟨b,rfl⟩ := root_code z a;rw [e];exact r b

end
end PhasePowers
