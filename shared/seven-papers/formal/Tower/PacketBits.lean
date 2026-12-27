import Tower.UniformInertOld
import Tower.UniformBatch

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Uniform Seven.Tower.Primes
noncomputable section

variable {a : Side} {p : ℕ} {g : O a}

theorem above_char (hp : p.Prime) (hg : Prime g) (hpg : g ∣ (p:O a)) :
    CharP (O a ⧸ ideal g) p := by
  let I := ideal g
  let _ : I.IsMaximal := maximal hg
  let f := Ideal.Quotient.mk I
  let _ := Ideal.Quotient.field I
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast f]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hpg)

theorem branch_unit (hp : p.Prime) (hl : 297 < p) (hg : Prime g) (hpg : g ∣ (p : O a))
    {k : ℤ} (hk : ¬(p : ℤ) ∣ k) : ¬ g ∣ -(k:O a)*thetaInt a := by
  let I := ideal g
  let _ : I.IsMaximal := maximal hg
  let f := Ideal.Quotient.mk I
  let _ := Ideal.Quotient.field I
  let _ : CharP (O a ⧸ I) p := above_char hp hg hpg
  intro h
  rcases hg.dvd_or_dvd h with div|div
  · apply hk
    rw [← CharP.intCast_eq_zero_iff (O a ⧸ I) p,← map_intCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_neg.mp div))
  · have e := (CharP.cast_eq_zero_iff (O a ⧸ I) p (Ideal.absNorm I)).mp
      (by rw [← map_natCast f]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem I))
    have h := Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem I).mpr (Ideal.mem_span_singleton.mpr div))
    have hx : I.absNorm ∣ (Algebra.norm ℤ (thetaInt a)).natAbs := by
      simpa only [Ideal.absNorm_span_singleton] using h
    have hn : Algebra.norm ℤ (thetaInt a) = if a = .J then -71 else 297 := by
      apply Int.cast_injective (α:=ℚ)
      rw [norm a]
      cases a <;> decide +kernel
    rw [hn] at hx
    exact (not_le_of_gt (show (if a = .J then (-71:ℤ) else 297).natAbs < p from by
      cases a <;> simp <;> omega)) (Nat.le_of_dvd (by cases a <;> decide) (e.trans hx))

theorem branch_val (hp : p.Prime) (hl : 297 < p) (hg : Prime g) (hpg : g ∣ (p : O a))
    (hval : vbit g (rat a p) = true) {d : ℤ} (hd : (p : ℤ) ∣ d) (ht : ¬(p : ℤ)^2 ∣ d) :
    vbit g (generalBranch a d) = true := by
  obtain ⟨k,rfl⟩ := hd
  have hk : ¬(p : ℤ) ∣ k := by
    rintro ⟨x,rfl⟩
    exact ht ⟨x,by ring⟩
  have hu := branch_unit hp hl hg hpg hk
  have nz : -(k : O a)*thetaInt a ≠ 0 := fun e => hu (e.symm ▸ dvd_zero _)
  have eq : -(((p:ℤ)*k:ℤ) : O a)*thetaInt a = (p:O a)*(-(k:O a)*thetaInt a) := by
    push_cast; ring
  rw [generalBranch,eq,img_mul (Nat.cast_ne_zero.mpr hp.ne_zero) nz,vbit_mul hg,
    vbit_unit hg hu]
  exact (Bool.xor_false _).trans hval

theorem norm_rat (a : Side) {l : ℕ} (hl : l.Prime) : normMap a (rat a l) = 1 := by
  change normMap a (cl ((l : O a) : K a)) = 1
  push_cast
  rw [normMap_cl _ (Nat.cast_ne_zero.mpr hl.ne_zero),
    show (l:K a) = algebraMap ℚ (K a) (l:ℚ) by simp,
    Algebra.norm_algebraMap,degree,cl_eq]
  exact ⟨(l:ℚ)^2,by ring⟩

end
#print axioms branch_val
#print axioms norm_rat
end Seven.Tower.Curves
