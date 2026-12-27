import Tower.Quartic

namespace Seven.Tower.Primes.Data
open Seven.Radicals
variable (D : Data)

/-- If a product of a base scalar q and the discriminant 45 + 24√3
has a square root in the quadratic subfield, its norm divided by q²
would produce a square root of 297 in the base. -/
lemma discriminant (avoid : ¬ D.good 85121) (n : ℕ) {s : L} (hs : s^2 = 3)
    (hn : s ∉ D.K n) {q : L} (hq : q ∈ D.K n) (h0 : q ≠ 0)
    (y : L) (hy : y ∈ ext (D.K n) s) : y^2 ≠ q * (45+24*s) := by
  intro ht
  have hr : s^2 ∈ D.K n := by rw [hs]; exact ofNat_mem _ _
  obtain ⟨a,ha,b,hb,e⟩ := expand hr hn hy
  have eq : (a^2+3*b^2-45*q)+(2*a*b-24*q)*s = 0 := by
    rw [e] at ht
    linear_combination ht - b^2*hs
  obtain ⟨e₁,e₂⟩ := independence (a:=a^2+3*b^2-45*q) (b:=2*a*b-24*q) hn
    (sub_mem (add_mem (pow_mem ha 2) (mul_mem (ofNat_mem _ _) (pow_mem hb 2)))
      (mul_mem (ofNat_mem _ _) hq))
    (sub_mem (mul_mem (mul_mem (ofNat_mem _ _) ha) hb) (mul_mem (ofNat_mem _ _) hq)) eq
  apply D.norm297 avoid n ((a^2-3*b^2)/q)
    (div_mem (sub_mem (pow_mem ha 2) (mul_mem (ofNat_mem _ _) (pow_mem hb 2))) hq)
  rw [div_pow, div_eq_iff (pow_ne_zero _ h0)]
  linear_combination (a^2+3*b^2+45*q)*e₁ - 3*(2*a*b+24*q)*e₂

lemma square_in_quartic (avoid : ¬ D.good 85121) (n : ℕ) (x : L) (h : quartic x = 0)
    (q : ℚ) (z : L) (hz : z ∈ ext (D.K n) x) (he : z^2 = algebraMap ℚ L q) :
    IsSquare (algebraMap ℚ (D.K n) q) ∨ IsSquare (algebraMap ℚ (D.K n) (q*3)) := by
  let s := subroot x
  let t := coordinate x
  have hs : s^2 = 3 := (coordinate_eq h).1
  have ht : t^2 = 45 + 24*s := by unfold s subroot t; ring
  have make (v : L) (hv : v ∈ D.K n) (w : ℚ) (hw : v^2 = algebraMap ℚ L w) :
      IsSquare (algebraMap ℚ (D.K n) w) :=
    ⟨⟨v,hv⟩,Subtype.ext (by change algebraMap ℚ L w = v*v; rw [← sq,hw])⟩
  have hn : s ∉ D.K n := by
    intro hmem
    have hh := D.independent_classes avoid n false false true false
      (make s hmem _ (by simpa [label] using hs))
    exact Bool.noConfusion hh.2.2.1
  have hu : t ∉ ext (D.K n) s := by
    intro hm
    exact D.discriminant avoid n hs hn (one_mem _) one_ne_zero t hm (by rw [one_mul,ht])
  have hv : t^2 ∈ ext (D.K n) s := by
    rw [ht]; exact add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) (root _ _))
  rw [quartic_extension h] at hz
  have hq := (D.K n).algebraMap_mem q
  have hr : z^2 ∈ D.K n := he.symm ▸ hq
  rcases descend hv hu hz (below (D.K n) s hr) with r|r
  · have h3 : s^2 ∈ D.K n := by rw [hs];exact ofNat_mem _ _
    rcases descend h3 hn r hr with u|u
    · exact .inl (make z u q he)
    · exact .inr (make (z*s) u (q*3) (by rw [mul_pow,hs,he,map_mul,map_ofNat]))
  · by_cases e : algebraMap ℚ L q = 0
    · exact .inl (make 0 (zero_mem _) q (by simp [e]))
    exact (D.discriminant avoid n hs hn hq e (z*t) r (by rw [mul_pow,he,ht])).elim

theorem quartic_labels (avoid : ¬ D.good 85121) (n : ℕ) (x : L) (h : quartic x = 0)
    (a b d : Bool) (z : L) (hz : z ∈ ext (D.K n) x)
    (he : z^2 = algebraMap ℚ L (label a b false d)) :
    a = false ∧ b = false ∧ d = false := by
  rcases D.square_in_quartic avoid n x h _ z hz he with hh|hh
  · have e := D.independent_classes avoid n a b false d hh
    exact ⟨e.1,e.2.1,e.2.2.2⟩
  · rw [show label a b false d * 3 = label a b true d by
      cases a <;> cases b <;> cases d <;> norm_num [label]] at hh
    exact Bool.noConfusion (D.independent_classes avoid n a b true d hh).2.2.1

#print axioms quartic_labels
end Seven.Tower.Primes.Data
