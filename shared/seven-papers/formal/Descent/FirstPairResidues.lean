import Descent.FirstPairIdeals

namespace Seven.Descent.FirstPair

open NumberField

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : O}

/-- The residue criterion is a statement in the actual quotient by the ideal. -/
def SquareAt (I : Ideal O) (x : O) : Prop := IsSquare (Ideal.Quotient.mk I x)

theorem Reduction.square_iff (a : Reduction p g) (x : O) :
    SquareAt (principal g) x ↔ IsSquare (a.map x) := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨a.equiv v, ?_⟩
    change a.equiv (Ideal.Quotient.mk (principal g) x) = _
    rw [hv,map_mul]
  · rintro ⟨v,hv⟩
    refine ⟨a.equiv.symm v, a.equiv.injective ?_⟩
    rw [map_mul,a.equiv.apply_symm_apply]
    exact hv

theorem Reduction.nonzero_iff (a : Reduction p g) (x : O) :
    x ∉ principal g ↔ a.map x ≠ 0 := by
  rw [ne_eq,a.map_zero_iff,principal,Ideal.mem_span_singleton]

theorem Reduction.map_coord (a : Reduction p g) (i j l m : ℤ) :
    a.map (atRoot i j l m) = coord (w p) (a.map z) i j l m := by
  simp [atRoot,coord]

/-- Each congruence has an explicit integral quotient on the basis 1, s, z, sz. -/
theorem P₀_z : P₀.map z = (⟨214,56⟩ : k 797) := by
  have hd : gammaP ∣ z - ((214 : ℤ) + (56 : ℤ)*s) := by
    refine ⟨atRoot 4 3 2 2, ?_⟩
    apply RingOfIntegers.ext
    decide +kernel
  rw [P₀.map_z hd]
  decide +kernel

theorem P₁_z : P₁.map z = (⟨584,741⟩ : k 797) := by
  have hd : mateP ∣ z - ((584 : ℤ) + (741 : ℤ)*s) := by
    refine ⟨atRoot 52 21 (-21) (-7), ?_⟩
    apply RingOfIntegers.ext
    decide +kernel
  rw [P₁.map_z hd]
  decide +kernel

theorem Q₀_z : Q₀.map z = (⟨1081,94⟩ : k 1181) := by
  have hd : gammaQ ∣ z - ((1081 : ℤ) + (94 : ℤ)*s) := by
    refine ⟨atRoot (-44) (-11) 20 8, ?_⟩
    apply RingOfIntegers.ext
    decide +kernel
  rw [Q₀.map_z hd]
  decide +kernel

theorem Q₁_z : Q₁.map z = (⟨101,1087⟩ : k 1181) := by
  have hd : mateQ ∣ z - ((101 : ℤ) + (1087 : ℤ)*s) := by
    refine ⟨atRoot (-5) (-24) (-21) (-19), ?_⟩
    apply RingOfIntegers.ext
    decide +kernel
  rw [Q₁.map_z hd]
  decide +kernel

theorem nonsquare_of_norm (u : k p)
    (hn : u.norm ≠ 0) (ht : u.norm ^ (p/2) ≠ 1) : ¬ IsSquare u := by
  rintro ⟨b,hb⟩
  apply ht
  apply (ZMod.euler_criterion p hn).mp
  exact ⟨b.norm,by rw [hb,map_mul]⟩

theorem P₀_values :
    P₀.map theta = ⟨733,790⟩ ∧ P₀.map y = ⟨795,1⟩ ∧
    P₀.map gammaQ = ⟨700,228⟩ ∧ P₀.map mateP = ⟨779,772⟩ := by
  simp only [theta,y,gammaQ,mateP,Reduction.map_coord,map_sub,map_ofNat,Reduction.map_s,P₀_z]
  decide +kernel

theorem P₁_values :
    P₁.map theta = ⟨94,15⟩ ∧ P₁.map y = ⟨795,1⟩ ∧
    P₁.map gammaQ = ⟨169,578⟩ ∧ P₁.map gammaP = ⟨779,772⟩ := by
  simp only [theta,y,gammaQ,gammaP,Reduction.map_coord,map_sub,map_ofNat,Reduction.map_s,P₁_z]
  decide +kernel

theorem Q₀_values :
    Q₀.map theta = ⟨1065,328⟩ ∧ Q₀.map y = ⟨1179,1⟩ ∧
    Q₀.map gammaP = ⟨583,653⟩ ∧ Q₀.map mateQ = ⟨72,9⟩ := by
  simp only [theta,y,gammaP,mateQ,Reduction.map_coord,map_sub,map_ofNat,Reduction.map_s,Q₀_z]
  decide +kernel

theorem Q₁_values :
    Q₁.map theta = ⟨146,861⟩ ∧ Q₁.map y = ⟨1179,1⟩ ∧
    Q₁.map gammaP = ⟨580,503⟩ ∧ Q₁.map gammaQ = ⟨72,9⟩ := by
  simp only [theta,y,gammaP,gammaQ,Reduction.map_coord,map_sub,map_ofNat,Reduction.map_s,Q₁_z]
  decide +kernel

theorem theta_marks :
    SquareAt (principal gammaP) theta ∧ ¬SquareAt (principal mateP) theta ∧
    SquareAt (principal gammaQ) theta ∧ ¬SquareAt (principal mateQ) theta := by
  rw [P₀.square_iff, P₁.square_iff, Q₀.square_iff, Q₁.square_iff,
    P₀_values.1, P₁_values.1, Q₀_values.1, Q₁_values.1]
  exact ⟨⟨⟨370,98⟩, by decide +kernel⟩, nonsquare_of_norm _ (by decide +kernel) (by decide +kernel),
    ⟨⟨105,294⟩, by decide +kernel⟩, nonsquare_of_norm _ (by decide +kernel) (by decide +kernel)⟩

theorem distinct_primes :
    principal gammaP ≠ principal mateP ∧ principal gammaQ ≠ principal mateQ := by
  obtain ⟨hp,hp',hq,hq'⟩ := theta_marks
  exact ⟨fun h => hp' (h ▸ hp), fun h => hq' (h ▸ hq)⟩

theorem markedP (I : Ideal O) :
    I.IsPrime ∧ (797 : O) ∈ I ∧ SquareAt I theta ↔ I = principal gammaP := by
  rw [← and_assoc,primesP]
  constructor
  · rintro ⟨h|rfl,ht⟩
    · exact h
    · exact (theta_marks.2.1 ht).elim
  · rintro rfl
    exact ⟨Or.inl rfl,theta_marks.1⟩

theorem markedQ (I : Ideal O) :
    I.IsPrime ∧ (1181 : O) ∈ I ∧ SquareAt I theta ↔ I = principal gammaQ := by
  rw [← and_assoc,primesQ]
  constructor
  · rintro ⟨h|rfl,ht⟩
    · exact h
    · exact (theta_marks.2.2.2 ht).elim
  · rintro rfl
    exact ⟨Or.inl rfl,theta_marks.2.2.1⟩

theorem y_marked :
    y ∉ principal gammaP ∧ SquareAt (principal gammaP) y ∧
    y ∉ principal gammaQ ∧ SquareAt (principal gammaQ) y := by
  rw [P₀.nonzero_iff,P₀.square_iff,Q₀.nonzero_iff,Q₀.square_iff,P₀_values.2.1,Q₀_values.2.1]
  exact ⟨by decide +kernel,⟨⟨315,692⟩,by decide +kernel⟩,
    by decide +kernel,⟨⟨249,1098⟩,by decide +kernel⟩⟩

theorem cross_nonsquare :
    ¬SquareAt (principal gammaP) gammaQ ∧ ¬SquareAt (principal mateP) gammaQ ∧
    ¬SquareAt (principal gammaQ) gammaP ∧ ¬SquareAt (principal mateQ) gammaP := by
  rw [P₀.square_iff,P₁.square_iff,Q₀.square_iff,Q₁.square_iff,
    P₀_values.2.2.1,P₁_values.2.2.1,Q₀_values.2.2.1,Q₁_values.2.2.1]
  refine ⟨?_,?_,?_,?_⟩ <;> exact nonsquare_of_norm _ (by decide +kernel) (by decide +kernel)

open Classical in
def bit (I : Ideal O) (x : O) : Bool := decide (¬ SquareAt I x)

theorem profile_bits :
    bit (principal gammaP) gammaQ = true ∧ bit (principal gammaQ) gammaP = true ∧
    bit (principal gammaP) y = false ∧ bit (principal gammaQ) y = false := by
  simp [bit,cross_nonsquare.1,cross_nonsquare.2.2.1,y_marked.2.1,y_marked.2.2.2]

end
end Seven.Descent.FirstPair
