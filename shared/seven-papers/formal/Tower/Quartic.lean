import Tower.Unramified

namespace Seven.Tower.Primes.Data
open Seven.Radicals Module IntermediateField
noncomputable section
variable (D : Data)

theorem norm297 (avoid : ¬ D.good 85121) (n : ℕ) (z : L) (hz : z ∈ D.K n) :
    z^2 ≠ 297 := by
  intro he
  have small : ∀ p : ℕ, 797 ≤ p → p.Prime → padicValRat p 297 = 0 := by
    intro p le hp
    let _ : Fact p.Prime := ⟨hp⟩
    have ha := unit_at hp (show Nat.Prime 3 by norm_num) (by omega)
    have hb := unit_at hp (show Nat.Prime 11 by norm_num) (by omega)
    norm_num at ha hb
    rw [show (297:ℚ) = 3^3*11 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
        padicValRat.pow,ha,hb,mul_zero,zero_add]
  have h := D.small_square avoid small n z hz (by simpa using he)
  revert h; decide +kernel

def quartic (x : L) := x^4-76*x^3-306*x^2-316*x-71
def coordinate (x : L) := (15+9*x)/(1-x)
def subroot (x : L) := (coordinate x^2-45)/24

theorem coordinate_eq {x : L} (h : quartic x = 0) :
    subroot x ^ 2 = 3 ∧ x = (coordinate x-15)/(coordinate x+9) := by
  have ht : 1-x ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at h
    norm_num [quartic] at h
  have hw : coordinate x + 9 ≠ 0 := by
    unfold coordinate
    field_simp
    norm_num
    ring_nf
    norm_num
    exact ht
  constructor
  · unfold subroot coordinate
    have key : ((15+9*x)^2-45*(1-x)^2)^2 = 3*24^2*(1-x)^4 := by
      unfold quartic at h
      linear_combination -432*h
    field_simp
    linear_combination key
  · rw [eq_div_iff hw]
    unfold coordinate
    field_simp
    ring

lemma adjunction {K H : IntermediateField ℚ L} {x : L} (hk : K ≤ H) (hx : x ∈ H) :
    ext K x ≤ H := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro y (hy|hy)
  · exact hk hy
  · obtain rfl := Set.mem_singleton_iff.mp hy
    exact hx

theorem quartic_extension {x : L} (h : quartic x = 0) (K : IntermediateField ℚ L) :
    ext K x = ext (ext K (subroot x)) (coordinate x) := by
  apply le_antisymm
  · apply adjunction ((below K (subroot x)).trans (below _ (coordinate x)))
    have ht := root (ext K (subroot x)) (coordinate x)
    have he := div_mem (sub_mem ht (ofNat_mem _ 15)) (add_mem ht (ofNat_mem _ 9))
    rwa [← (coordinate_eq h).2] at he
  · have hc : coordinate x ∈ ext K x :=
      div_mem (add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) (root K x)))
        (sub_mem (one_mem _) (root K x))
    have hs : subroot x ∈ ext K x :=
      div_mem (sub_mem (pow_mem hc 2) (ofNat_mem _ 45)) (ofNat_mem _ 24)
    exact adjunction (adjunction (below K x) hs) hc

/-- Adjoining a root of the original quartic still multiplies the degree
by four after adjoining any number of the prescribed radicals. -/
theorem quartic_degree (avoid : ¬ D.good 85121) (n : ℕ) (x : L) (h : quartic x = 0) :
    finrank ℚ (ext (D.K n) x) = 4 * 2^n := by
  let K := D.K n
  let s := subroot x
  let t := coordinate x
  have hs : s^2 = 3 := (coordinate_eq h).1
  have ht : t^2 = 45 + 24*s := by unfold s subroot t; ring
  have hn : s ∉ K := by
    intro hmem
    have hh := D.independent_classes avoid n false false true false (by
      simp only [label, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, map_ofNat]
      exact ⟨⟨s,hmem⟩,Subtype.ext (by change (3:L) = s*s; rw [← sq,hs])⟩)
    exact Bool.noConfusion hh.2.2.1
  have hr : s^2 ∈ K := by rw [hs]; exact ofNat_mem _ _
  have hu : t ∉ ext K s := by
    intro hm
    obtain ⟨a,ha,b,hb,e⟩ := expand hr hn hm
    have eq : (a^2+3*b^2-45)+(2*a*b-24)*s = 0 := by
      rw [e] at ht
      linear_combination ht - b^2*hs
    obtain ⟨e₁,e₂⟩ := independence (a:=a^2+3*b^2-45) (b:=2*a*b-24) hn
      (sub_mem (add_mem (pow_mem ha 2) (mul_mem (ofNat_mem _ _) (pow_mem hb 2))) (ofNat_mem _ _))
      (sub_mem (mul_mem (mul_mem (ofNat_mem _ _) ha) hb) (ofNat_mem _ _)) eq
    apply D.norm297 avoid n (a^2-3*b^2)
      (sub_mem (pow_mem ha 2) (mul_mem (ofNat_mem _ _) (pow_mem hb 2)))
    linear_combination (a^2+3*b^2+45)*e₁ - 3*(2*a*b+24)*e₂
  have hv : t^2 ∈ ext K s := by
    rw [ht]; exact add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) (root K s))
  have hd : finrank ℚ K = 2^n := (D.tower avoid).2.1 n
  have _ : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hd]; positivity)
  have hd' := doubles hr hn
  have _ : FiniteDimensional ℚ (ext K s) := Module.finite_of_finrank_pos (by rw [hd',hd]; positivity)
  rw [quartic_extension h]
  change finrank ℚ (ext (ext K s) t) = _
  rw [doubles hv hu, hd',hd]
  ring

end
#print axioms quartic_degree
end Seven.Tower.Primes.Data
