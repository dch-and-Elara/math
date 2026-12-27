import Tower.Labels

namespace Seven.Tower.Primes.Data
open Seven.Radicals
variable (D : Data)

theorem test_norm (avoid : ¬ D.good 85121) (n : ℕ) (w : L) (hw : w ∈ D.K n)
    (a : ℚ) (ha : a = 33 ∨ a = -11 ∨ a = -363) : w^2 ≠ algebraMap ℚ L a := by
  intro he
  have small : ∀ p : ℕ, 797 ≤ p → p.Prime → padicValRat p a = 0 := by
    intro p le hp
    let _ : Fact p.Prime := ⟨hp⟩
    have h3 := unit_at hp (show Nat.Prime 3 by norm_num) (by omega)
    have h11 := unit_at hp (show Nat.Prime 11 by norm_num) (by omega)
    norm_num at h3 h11
    rcases ha with rfl|rfl|rfl
    · rw [show (33:ℚ) = 3*11 by norm_num,padicValRat.mul (by norm_num) (by norm_num),h3,h11,zero_add]
    · rw [padicValRat.neg,h11]
    · rw [padicValRat.neg, show (363:ℚ) = 3*11^2 by norm_num,
        padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow,h3,h11,mul_zero,zero_add]
  have h := D.small_square avoid small n w hw he
  rcases ha with rfl|rfl|rfl <;> revert h <;> decide +kernel

lemma exclude (avoid : ¬ D.good 85121) (n : ℕ) {s : L} (hs : s^2 = 3)
    (hn : s ∉ D.K n) {q : L} (hq : q ∈ D.K n) (h0 : q ≠ 0)
    {A B : L} (ha : A ∈ D.K n) (hb : B ∈ D.K n)
    (test : A^2-3*B^2 = 33 ∨ A^2-3*B^2 = -11 ∨ A^2-3*B^2 = -363)
    (y : L) (hy : y ∈ ext (D.K n) s) : y^2 ≠ q * (A + B*s) := by
  intro ht
  have hr : s^2 ∈ D.K n := by rw [hs]; exact ofNat_mem _ _
  obtain ⟨a,h₁,b,h₂,e⟩ := expand hr hn hy
  have eq : (a^2+3*b^2-A*q)+(2*a*b-B*q)*s = 0 := by
    rw [e] at ht
    linear_combination ht - b^2*hs
  obtain ⟨e₁,e₂⟩ := independence (a:=a^2+3*b^2-A*q) (b:=2*a*b-B*q) hn
    (sub_mem (add_mem (pow_mem h₁ 2) (mul_mem (ofNat_mem _ _) (pow_mem h₂ 2))) (mul_mem ha hq))
    (sub_mem (mul_mem (mul_mem (ofNat_mem _ _) h₁) h₂) (mul_mem hb hq)) eq
  have hu : (a^2-3*b^2)/q ∈ D.K n :=
    div_mem (sub_mem (pow_mem h₁ 2) (mul_mem (ofNat_mem _ _) (pow_mem h₂ 2))) hq
  have ee : ((a^2-3*b^2)/q)^2 = A^2-3*B^2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ h0)]
    linear_combination (a^2+3*b^2+A*q)*e₁ - 3*(2*a*b+B*q)*e₂
  rcases test with ht|ht|ht
  · apply D.test_norm avoid n _ hu 33 (by decide)
    rw [ee,ht,map_ofNat]
  · apply D.test_norm avoid n _ hu (-11) (by decide)
    rw [ee,ht,map_neg,map_ofNat]
  · apply D.test_norm avoid n _ hu (-363) (by decide)
    rw [ee,ht,map_neg,map_ofNat]

noncomputable def originalModel (z : L) := z^4-2*z^3-3*z^2+4*z+1

/-- Test the three repeated labels together, inside the actual compositum
of the tower with the original quartic field. -/
theorem mixed (avoid : ¬ D.good 85121) (n : ℕ) (z : L) (h : originalModel z = 0)
    (a b c : Bool) (y : L) (hy : y ∈ ext (D.K n) z)
    (he : y^2 = algebraMap ℚ L (label a b false false) * (if c then 2-z^2 else 1)) :
    a = false ∧ b = false ∧ c = false := by
  let K := D.K n
  let s := z^2-z-2
  let t := 2*z-1
  let q := algebraMap ℚ L (label a b false false)
  have hq : q ∈ K := K.algebraMap_mem _
  have h0 : q ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr
    (by cases a <;> cases b <;> norm_num [label])
  have hs : s^2 = 3 := by unfold s;unfold originalModel at h;linear_combination h
  have ht : t^2 = 9+4*s := by unfold s t;ring
  have make (v : L) (hv : v ∈ K) (w : ℚ) (hw : v^2 = algebraMap ℚ L w) :
      IsSquare (algebraMap ℚ K w) :=
    ⟨⟨v,hv⟩,Subtype.ext (by change algebraMap ℚ L w = v*v; rw [← sq,hw])⟩
  have hn : s ∉ K := by
    intro hmem
    have hh := D.independent_classes avoid n false false true false
      (make s hmem _ (by simpa [label] using hs))
    exact Bool.noConfusion hh.2.2.1
  have hu : t ∉ ext K s := by
    intro hm
    exact D.exclude avoid n hs hn (one_mem _) one_ne_zero (ofNat_mem _ 9) (ofNat_mem _ 4)
      (by norm_num) t hm (by rw [one_mul,ht])
  have hv : t^2 ∈ ext K s := by
    rw [ht]; exact add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) (root K s))
  have ha : ext K z ≤ ext (ext K s) t := by
    apply adjunction ((below K s).trans (below _ t))
    have H := div_mem (add_mem (root (ext K s) t) (one_mem _)) (ofNat_mem _ 2)
    rwa [show (t+1)/2 = z by unfold t;ring] at H
  have hy' := ha hy
  have lo := below K s hq
  cases c with
  | false =>
    change y^2 = q*1 at he
    rw [mul_one] at he
    rcases descend hv hu hy' (by rw [he];exact lo) with u|u
    · have hr : s^2 ∈ K := by rw [hs]; exact ofNat_mem _ _
      rcases descend hr hn u (by rw [he];exact hq) with v|v
      · have hh := D.independent_classes avoid n a b false false (make y v _ he)
        exact ⟨hh.1,hh.2.1,rfl⟩
      · have hh := D.independent_classes avoid n a b true false
          (make (y*s) v _ (by rw [mul_pow,he,hs]; cases a <;> cases b <;> norm_num [q,label]))
        exact Bool.noConfusion hh.2.2.1
    · exact (D.exclude avoid n hs hn hq h0 (ofNat_mem _ 9) (ofNat_mem _ 4) (by norm_num) (y*t) u (by rw [mul_pow,he,ht])).elim
  | true =>
    change y^2 = q*(2-z^2) at he
    let v := y*(z-s)
    have vmem : v ∈ ext (ext K s) t :=
      mul_mem hy' (sub_mem (ha (root K z)) (below (ext K s) t (root K s)))
    have ve : v^2 = q*(1+(-2)*s) := by
      unfold v
      rw [mul_pow,he]
      unfold s
      unfold originalModel at h
      linear_combination q * (-z^2+2*z+3) * h
    have vlo : v^2 ∈ ext K s := by
      rw [ve]
      exact mul_mem lo (add_mem (one_mem _) (mul_mem (neg_mem (ofNat_mem _ _)) (root K s)))
    rcases descend hv hu vmem vlo with u|u
    · exact (D.exclude avoid n hs hn hq h0 (one_mem _) (neg_mem (ofNat_mem _ 2)) (by norm_num) v u ve).elim
    · exfalso
      apply D.exclude avoid n hs hn hq h0 (neg_mem (ofNat_mem _ 15)) (neg_mem (ofNat_mem _ 14)) (by norm_num) (v*t) u
      rw [mul_pow,ve,ht]
      linear_combination -8*q*hs

#print axioms mixed
end Seven.Tower.Primes.Data
