import Affine.TwoGroup
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

namespace Affine.FiniteAlphabet

universe u

variable (R : Type u) [CommRing R] [Fintype R]

theorem finite_ring_local_factors :
    ∃ (n : ℕ), 0 < n ∧ Nonempty
      (R ≃+* ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ n) := by
  let _ : IsArtinianRing R := isArtinian_of_finite
  obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := R)
  have hs : nilradical R ^ (n + 1) = ⊥ := by rw [pow_succ, hn]; simp
  let e : (R ⧸ nilradical R ^ (n+1)) ≃+* R := hs ▸ RingEquiv.quotientBot R
  exact ⟨n+1, Nat.zero_lt_succ _, ⟨e.symm.trans
    (IsArtinianRing.quotNilradicalPowEquivPi R (n+1)).toRingEquiv⟩⟩

omit [Fintype R] in
theorem maximal_power_quotient_nontrivial (I : MaximalSpectrum R) {n : ℕ} (hn : 0 < n) :
    Nontrivial (R ⧸ I.asIdeal ^ n) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  have h : I.asIdeal ^ n ≤ I.asIdeal := by
    simpa using (Ideal.pow_le_pow_right (I := I.asIdeal) hn)
  exact fun he => I.isMaximal.ne_top (top_le_iff.mp (he ▸ h))

theorem nonlocal_product_decomposition [Nontrivial R] (hnl : ¬ IsLocalRing R) :
    ∃ (A B : Type u) (_ : CommRing A) (_ : CommRing B)
      (_ : Fintype A) (_ : Fintype B) (_ : Nontrivial A) (_ : Nontrivial B),
      Nonempty (R ≃+* A × B) := by
  classical
  let _ : IsArtinianRing R := isArtinian_of_finite
  have hnt : Nontrivial (MaximalSpectrum R) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    let _ := h
    exact hnl IsLocalRing.of_singleton_maximalSpectrum
  obtain ⟨I,J,hIJ⟩ := exists_pair_ne (MaximalSpectrum R)
  obtain ⟨n,hn,⟨e⟩⟩ := finite_ring_local_factors R
  let K (I : MaximalSpectrum R) := R ⧸ I.asIdeal ^ n
  let _ (I : MaximalSpectrum R) : Nontrivial (K I) := maximal_power_quotient_nontrivial R I hn
  let e' := RingEquiv.piEquivPiSubtypeProd (· = I) K
  let A := ∀ i : {i : MaximalSpectrum R // i = I}, K i
  let B := ∀ i : {i : MaximalSpectrum R // i ≠ I}, K i
  let _ : Inhabited {i : MaximalSpectrum R // i = I} := ⟨⟨I,rfl⟩⟩
  let _ : Inhabited {i : MaximalSpectrum R // i ≠ I} := ⟨⟨J,Ne.symm hIJ⟩⟩
  let _ (i : MaximalSpectrum R) : Fintype (K i) := Fintype.ofFinite _
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  exact ⟨A,B,inferInstance,inferInstance,Fintype.ofFinite _,Fintype.ofFinite _,
    Pi.nontrivial,Pi.nontrivial,⟨e.trans e'⟩⟩

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.nonlocal_product_decomposition
