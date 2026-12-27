import Tower.Mixed
import Tower.Height

namespace Seven.Tower.Primes.Data
open Seven.Radicals Seven.Tower.Height
noncomputable section

lemma norm_square {K : IntermediateField ℚ L} {t : L} (ht : t^2 ∈ K) (hn : t ∉ K)
    {y A B : L} (hy : y ∈ ext K t) (ha : A ∈ K) (hb : B ∈ K)
    (he : y^2 = A+B*t) : ∃ u ∈ K, u^2 = A^2-B^2*t^2 := by
  obtain ⟨a,h₁,b,h₂,e⟩ := expand ht hn hy
  have eq : (a^2+b^2*t^2-A)+(2*a*b-B)*t = 0 := by
    rw [e] at he
    linear_combination he
  obtain ⟨e₁,e₂⟩ := independence (a:=a^2+b^2*t^2-A) (b:=2*a*b-B) hn
    (sub_mem (add_mem (pow_mem h₁ 2) (mul_mem (pow_mem h₂ 2) ht)) ha)
    (sub_mem (mul_mem (mul_mem (ofNat_mem _ _) h₁) h₂) hb) eq
  refine ⟨a^2-b^2*t^2,sub_mem (pow_mem h₁ 2) (mul_mem (pow_mem h₂ 2) ht),?_⟩
  rw [← sub_eq_zero.mp e₁,← sub_eq_zero.mp e₂]
  ring

variable (D : Data)

def theta (z : L) := 16*z^3-36*z^2-40*z+73

theorem norm_step (avoid : ¬ D.good 85121) (n : ℕ)
    (s t : L) (hs : s^2 = 3) (ht : t^2 = 9+4*s) (hn : s ∉ D.K n)
    (u : L) (hu : u ∈ ext (D.K n) s) (h0 : u ≠ 0)
    (y : L) (hy : y ∈ ext (ext (D.K n) s) t) :
    y^2 ≠ u*((19-12*s)+(8*s-14)*t) := by
  intro he
  let K := D.K n
  let E := ext K s
  have hnt : t ∉ E := by
    intro hm
    exact D.exclude avoid n hs hn (one_mem _) one_ne_zero (ofNat_mem _ 9) (ofNat_mem _ 4)
      (by norm_num) t hm (by rw [one_mul,ht])
  have hv : t^2 ∈ E := by rw [ht]; exact add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) (root K s))
  have hA : u*(19-12*s) ∈ E :=
    mul_mem hu (sub_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) (root K s)))
  have hB : u*(8*s-14) ∈ E :=
    mul_mem hu (sub_mem (mul_mem (ofNat_mem _ _) (root K s)) (ofNat_mem _ _))
  obtain ⟨w,hw,ew⟩ := norm_square hv hnt hy hA hB (by rw [he];ring)
  have e : (w/u)^2 = -11+8*s := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ h0),ew,ht]
    linear_combination u^2*(464-256*s)*hs
  have hr : s^2 ∈ K := by rw [hs];exact ofNat_mem _ _
  obtain ⟨v,hv',ev⟩ := norm_square hr hn (div_mem hw hu)
    (neg_mem (ofNat_mem _ 11)) (ofNat_mem _ 8) e
  apply D.branch_norm avoid n
  refine ⟨⟨v,hv'⟩,Subtype.ext ?_⟩
  change (-71 : L) = v*v
  rw [← sq,ev,hs]
  norm_num

theorem no_branch (avoid : ¬ D.good 85121) (n : ℕ) (z : L) (h : originalModel z = 0)
    (a b c : Bool) (y : L) (hy : y ∈ ext (D.K n) z) :
    y^2 ≠ algebraMap ℚ L (label a b false false) * (if c then 2-z^2 else 1) * (-theta z) := by
  intro he
  let K := D.K n
  let s := z^2-z-2
  let t := 2*z-1
  let q := algebraMap ℚ L (label a b false false)
  have hq : q ∈ K := K.algebraMap_mem _
  have h0 : q ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr
    (by cases a <;> cases b <;> norm_num [label])
  have hs : s^2 = 3 := by unfold s;unfold originalModel at h;linear_combination h
  have ht : t^2 = 9+4*s := by unfold s t;ring
  have hn : s ∉ K := by
    intro hmem
    have hh := D.independent_classes avoid n false false true false (by
      simp only [label, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, map_ofNat]
      exact ⟨⟨s,hmem⟩,Subtype.ext (by change (3:L) = s*s; rw [← sq,hs])⟩)
    exact Bool.noConfusion hh.2.2.1
  have ha : ext K z ≤ ext (ext K s) t := by
    apply adjunction ((below K s).trans (below _ t))
    have H := div_mem (add_mem (root (ext K s) t) (one_mem _)) (ofNat_mem _ 2)
    rwa [show (t+1)/2 = z by unfold t;ring] at H
  have hy' := ha hy
  have lo := below K s hq
  have tx : theta z = (19-12*s)+(8*s-14)*t := by unfold theta s t;ring
  cases c with
  | false =>
    change y^2 = q*1*(-theta z) at he
    apply D.norm_step avoid n s t hs ht hn (-q) (neg_mem lo) (neg_ne_zero.mpr h0) y hy'
    rw [he,tx];ring
  | true =>
    change y^2 = q*(2-z^2)*(-theta z) at he
    have unit : 1-2*s ≠ 0 := by
      intro e
      have f : (11:L) = 0 := by linear_combination -(1+2*s)*e - 4*hs
      norm_num at f
    have hu : -q*(1-2*s) ∈ ext K s :=
      mul_mem (neg_mem lo) (sub_mem (one_mem _) (mul_mem (ofNat_mem _ _) (root K s)))
    have hyz := mul_mem hy' (sub_mem (ha (root K z)) (below (ext K s) t (root K s)))
    apply D.norm_step avoid n s t hs ht hn _ hu (mul_ne_zero (neg_ne_zero.mpr h0) unit) _ hyz
    have hid : (2-z^2)*(z-s)^2 = 1-2*s := by
      unfold s; unfold originalModel at h
      linear_combination (-z^2+2*z+3)*h
    rw [mul_pow,he,tx]
    linear_combination -q*((19-12*s)+(8*s-14)*t)*hid

end
#print axioms no_branch
end Seven.Tower.Primes.Data
