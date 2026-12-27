import Descent.GlobalReal

namespace Seven.Descent.Global

open NumberField Polynomial Seven.Mumford
noncomputable section

/-- Quartic factor in the integral monic model after X = d*x, Y = d^2*y. -/
def monicQuartic {R : Type*} [CommRing R] (a : Side) (d X : R) : R :=
  match a with
  | .J => X^4 - 76*d*X^3 - 306*d^2*X^2 - 316*d^3*X - 71*d^4
  | .B => X^4 - 60*d*X^3 + 798*d^2*X^2 - 3852*d^3*X + 297*d^4

theorem monicQuartic_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : Side) (d x : R) :
    φ (monicQuartic a d x) = monicQuartic a (φ d) (φ x) := by
  cases a <;> simp only [monicQuartic,map_add,map_sub,map_mul,map_pow,map_ofNat]

theorem monic_equation {R : Type*} [CommRing R] (a : Side) (d x : R) :
    (d*x)*monicQuartic a d (d*x) = d^4 * a.curve d x := by
  cases a <;> simp [monicQuartic,Side.curve,Side.quartic] <;> ring

theorem monic_factor_root (a : Side) (d : K a) :
    monicQuartic a d (d * theta a) = 0 := by
  have h : a.quartic (theta a) = 0 := by
    cases a <;> decide +kernel
  have he : monicQuartic a d (d * theta a) = d^4 * a.quartic (theta a) := by
    cases a <;> simp [monicQuartic,Side.quartic] <;> ring
  rw [he,h,mul_zero]

theorem theta_ne_zero (a : Side) : theta a ≠ 0 := by cases a <;> decide +kernel

theorem theta_generates (a : Side) :
    IntermediateField.adjoin ℚ ({theta a} : Set (K a)) = ⊤ := by
  let A := IntermediateField.adjoin ℚ ({theta a} : Set (K a))
  have ht : theta a ∈ A := IntermediateField.subset_adjoin _ _ (by simp)
  have hq (q : QPoly) : QPoly.eval (theta a) q ∈ A := by
    induction q with
    | nil => exact A.zero_mem
    | cons c q ih => exact A.add_mem (A.algebraMap_mem c) (A.mul_mem ht ih)
  let inv := if a = .J then inverseE else inverseF
  have he : QPoly.eval (theta a) inv = root a := by cases a <;> decide +kernel
  have hle : IntermediateField.adjoin ℚ ({root a} : Set (K a)) ≤ A :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (he ▸ hq inv))
  rw [generates] at hle
  exact top_unique hle

theorem scaled_theta_generates (a : Side) (d : ℚ) (hd : d ≠ 0) :
    IntermediateField.adjoin ℚ ({(d : K a) * theta a} : Set (K a)) = ⊤ := by
  let A := IntermediateField.adjoin ℚ ({(d : K a) * theta a} : Set (K a))
  have ht : (d : K a) * theta a ∈ A := IntermediateField.subset_adjoin _ _ (by simp)
  have he : (algebraMap ℚ (K a)) d⁻¹ * ((d : K a) * theta a) = theta a := by
    change (algebraMap ℚ (K a)) d⁻¹ * ((algebraMap ℚ (K a)) d * theta a) = _
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hd,map_one,one_mul]
  have hle : IntermediateField.adjoin ℚ ({theta a} : Set (K a)) ≤ A :=
    IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (he ▸ A.mul_mem (A.algebraMap_mem _) ht))
  rw [theta_generates] at hle
  exact top_unique hle

theorem scaled_theta_degree (a : Side) (d : ℚ) (hd : d ≠ 0) :
    (minpoly ℚ ((d : K a) * theta a)).natDegree = 4 := by
  have h := (PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ ((d : K a) * theta a))
    (scaled_theta_generates a d hd)).finrank
  rw [PowerBasis.ofAdjoinSimpleEqTop_dim,degree] at h
  exact h.symm

set_option maxHeartbeats 1800000 in
theorem monic_factor_minpoly (a : Side) (d : ℚ) (hd : d ≠ 0) :
    minpoly ℚ ((d : K a) * theta a) = monicQuartic a (C d) X := by
  let z := (d : K a) * theta a
  let hz : IsIntegral ℚ z := IsIntegral.of_finite _ _
  have hdeg : (minpoly ℚ z).natDegree = 4 := scaled_theta_degree a d hd
  have shape (b c e f : ℚ) :
      let P := X^4 + (C b * X^3 + C c * X^2 + C e * X + C f)
      P.Monic ∧ P.natDegree ≤ 4 :=
    ⟨monic_X_pow_add (by compute_degree!),by compute_degree!⟩
  have ⟨hm,hf⟩ : (monicQuartic a (C d) X).Monic ∧ (monicQuartic a (C d) X).natDegree ≤ 4 := by
    cases a
    · convert shape (-76*d) (-306*d^2) (-316*d^3) (-71*d^4) using 1 <;>
        simp only [monicQuartic,map_neg,map_mul,map_pow,map_ofNat] <;> ring_nf
    · convert shape (-60*d) (798*d^2) (-3852*d^3) (297*d^4) using 1 <;>
        simp only [monicQuartic,map_neg,map_mul,map_pow,map_ofNat] <;> ring_nf
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hz) hm
    (minpoly.dvd ℚ z (by
      change (aeval z).toRingHom (monicQuartic a (C d) X) = 0
      rw [monicQuartic_map]
      change monicQuartic a (aeval z (C d)) (aeval z X) = 0
      rw [aeval_C,aeval_X]
      exact monic_factor_root a (d : K a)))
    (hdeg ▸ hf)).symm

def monicQuintic {R : Type*} [CommRing R] (a : Side) (d : R) : R[X] :=
  X * monicQuartic a (C d) X

theorem monic_quintic_data (a : Side) (d : ℚ) (hd : d ≠ 0) :
    (monicQuintic a d).Monic ∧ (monicQuintic a d).natDegree = 5 := by
  rw [monicQuintic,← monic_factor_minpoly a d hd]
  have hm := minpoly.monic (IsIntegral.of_finite ℚ ((d : K a) * theta a))
  exact ⟨monic_X.mul hm,by rw [natDegree_mul X_ne_zero hm.ne_zero,natDegree_X,scaled_theta_degree a d hd]⟩

theorem monic_quintic_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : Side) (d : R) : (monicQuintic a d).map φ = monicQuintic a (φ d) := by
  change (mapRingHom φ) (monicQuintic a d) = _
  rw [monicQuintic,monicQuintic,map_mul,monicQuartic_map]
  simp

/-- Bézout constants for the quintic and derivative, with denominators
cleared before homogenizing the identities in the twist parameter. -/
def bezoutConstant : Side → ℕ
  | .J => 5451055104
  | .B => 615662125056

set_option maxHeartbeats 1500000 in
private theorem bezout_identity {R : Type*} [CommRing R] (a : Side) (d : R) :
    ∃ u v : R[X], u * monicQuintic a d + v * (monicQuintic a d).derivative =
      C (bezoutConstant a * d^8) := by
  let D := C d
  have hD (n : ℕ) : derivative ((C d)^n) = 0 := by rw [← map_pow,derivative_C]
  cases a
  · refine ⟨-21082525*X^3 + 1289352395*D*X^2 + 3406758425*D^2*X + 1645322777*D^3,
      4216505*X^4 - 321961355*D*X^3 - 1174545877*D^2*X^2 - 961913369*D^3*X -
        76775424*D^4,?_⟩
    simp [monicQuintic,monicQuartic,bezoutConstant,D,Polynomial.derivative_mul,hD,C_ofNat]
    ring
  · refine ⟨-70964425*X^3 + 3403483935*D*X^2 - 33842726235*D^2*X + 107991820773*D^3,
      14192885*X^4 - 851011407*D*X^3 + 11292173823*D^2*X^2 - 54221105637*D^3*X +
        2072936448*D^4,?_⟩
    simp [monicQuintic,monicQuartic,bezoutConstant,D,Polynomial.derivative_mul,hD,C_ofNat]
    ring

theorem monic_separable_of {R : Type*} [Field R] (a : Side) (d : R)
    (h : (bezoutConstant a : R) * d^8 ≠ 0) : (monicQuintic a d).Separable := by
  obtain ⟨u,v,he⟩ := bezout_identity a d
  let t := (bezoutConstant a : R) * d^8
  refine ⟨C t⁻¹*u,C t⁻¹*v,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,he,← C_mul,inv_mul_cancel₀ h,map_one]

theorem monic_separable_q (a : Side) (d : ℚ) (hd : d ≠ 0) :
    (monicQuintic a d).Separable :=
  monic_separable_of a d (mul_ne_zero (by cases a <;> norm_num [bezoutConstant]) (pow_ne_zero _ hd))

theorem monic_good (a : Side) (d : ℤ) {p : ℕ} (hp : p.Prime)
    (h : ¬p ∣ 2*3*11*71*d.natAbs) : p ≠ 2 ∧ (monicQuintic a (d : ZMod p)).Separable := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : ¬p ∣ (2*3*11*71 : ℕ) := fun h' => h (h'.trans (dvd_mul_right _ _))
  have hd : ¬p ∣ d.natAbs := fun h' => h (h'.trans (dvd_mul_left _ _))
  have hv : bezoutConstant a ∣ (2*3*11*71 : ℕ)^15 := by cases a <;> decide
  have hn : (bezoutConstant a : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun h' => hb (hp.dvd_of_dvd_pow (h'.trans hv))
  have hd' : (d : ZMod p) ≠ 0 := by
    rwa [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  refine ⟨?_,monic_separable_of a _ (mul_ne_zero hn (pow_ne_zero _ hd'))⟩
  rintro rfl
  exact hb (by decide)

def Witness.avoidsZero : Witness → Prop
  | .branch => True
  | .real x | .rational x .. => x ≠ 0
  | .quadratic a b x y .. => x^2 + b*x*y - a*y^2 ≠ 0 ∧ b^2 + 4*a ≠ 0

instance (w : Witness) : Decidable (Witness.avoidsZero w) :=
  match w with
  | .branch => inferInstanceAs (Decidable True)
  | .real x | .rational x .. => inferInstanceAs (Decidable (x ≠ 0))
  | .quadratic a b x y .. =>
    inferInstanceAs (Decidable (x^2 + b*x*y - a*y^2 ≠ 0 ∧ b^2 + 4*a ≠ 0))

theorem witness_avoids_zero {r : Run} (hr : r ∈ Archive.allRuns) {row : LocalRow}
    (hw : row ∈ r.localRows) {w : Witness} (hm : w ∈ row.witnesses) : Witness.avoidsZero w := by
  have h : Archive.allRuns.all (fun r => r.localRows.all fun row =>
      row.witnesses.all fun w => decide (Witness.avoidsZero w)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h r hr) row hw) w hm)

theorem scaled_quadratic_norm {R : Type*} [CommRing R] (d θ : R)
    (a b x y : ℤ) (e : ℕ) (u v r s : ℤ) :
    (⟨d*((x : R)-θ),d*(y : R)⟩ : QuadraticAlgebra R (a : R) (b : R)).norm =
      d^2 * (Witness.quadratic a b x y e u v r s).squareclassRepresentative 1 θ := by
  rw [Witness.quadratic_representative_norm]
  simp [QuadraticAlgebra.norm]
  ring

theorem finite_factor_count (a : Side) {p : ℕ} (hp : p ∈ support) :
    Nat.card {I : Ideal (O a) // I.IsPrime ∧ (p : O a) ∈ I} = (above a p).length := by
  let A := {I : Ideal (O a) // I.IsPrime ∧ (p : O a) ∈ I}
  let xs := above a p
  let f (i : Fin xs.length) : A :=
    ⟨ideal xs[i],(above_iff hp _).mpr ⟨xs[i],List.getElem_mem i.isLt,rfl⟩⟩
  have hlt (i j : Fin xs.length) (h : i < j) : f i ≠ f j := by
    intro he
    have hI : ideal xs[i] = ideal xs[j] := congrArg Subtype.val he
    have hm : xs[j] ∈ ideal xs[i] := hI.symm ▸ Ideal.mem_span_singleton_self xs[j]
    exact ((packets a hp).distinct.rel_getElem_of_lt i.isLt j.isLt h) (Ideal.mem_span_singleton.mp hm)
  have hi : Function.Injective f := by
    intro i j he
    exact (lt_trichotomy i j).resolve_left (fun h => hlt i j h he) |>.resolve_right
      (fun h => hlt j i h he.symm)
  have hs : Function.Surjective f := by
    rintro ⟨I,hI⟩
    obtain ⟨x,hx,rfl⟩ := (above_iff hp I).mp hI
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨i,hi⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_fin]

theorem real_root_count (a : Side) : Nat.card (K a →+* ℝ) = a.boxes.length := by
  obtain ⟨xs,h⟩ := real_frames_exist a
  rw [← Nat.card_congr (realSlots h),Nat.card_fin,← h.length_eq]

#print axioms monic_factor_minpoly
#print axioms monic_quintic_data
#print axioms monic_good

end
end Seven.Descent.Global
