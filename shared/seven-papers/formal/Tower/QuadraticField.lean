import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Seven.Radicals
open IntermediateField Module
variable {L : Type} [Field L] [Algebra ℚ L]
noncomputable section

def ext (K : IntermediateField ℚ L) (z : L) :=
  IntermediateField.adjoin ℚ ((K : Set L) ∪ {z})

theorem below (K : IntermediateField ℚ L) (z : L) : K ≤ ext K z :=
  fun _ ha => subset_adjoin ℚ _ (Or.inl ha)

theorem root (K : IntermediateField ℚ L) (z : L) : z ∈ ext K z :=
  subset_adjoin ℚ _ (Or.inr rfl)

variable {K : IntermediateField ℚ L} {z : L}

theorem independence (hn : z ∉ K) {a b : L} (ha : a ∈ K) (hb : b ∈ K)
    (h : a+b*z = 0) : a=0 ∧ b=0 := by
  by_cases e : b=0
  · exact ⟨by simpa [e] using h,e⟩
  · exfalso
    apply hn
    have he : z = -a/b := by rw [eq_div_iff e]; linear_combination h
    rw [he]
    exact K.div_mem (K.neg_mem ha) hb

theorem expand (hs : z^2 ∈ K) (hn : z ∉ K) {x : L} (hx : x ∈ ext K z) :
    ∃ a ∈ K, ∃ b ∈ K, x = a+b*z := by
  apply IntermediateField.adjoin_induction ℚ (motive := fun t _ => ∃ a ∈ K, ∃ b ∈ K, t = a+b*z)
    _ _ _ _ _ hx
  · rintro t (ht | ht)
    · exact ⟨t,ht,0,K.zero_mem,by ring⟩
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact ⟨0,K.zero_mem,1,K.one_mem,by ring⟩
  · intro u
    exact ⟨_,K.algebraMap_mem u,0,K.zero_mem,by ring⟩
  · rintro _ _ _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨a+c,K.add_mem ha hc,b+d,K.add_mem hb hd,by ring⟩
  · rintro _ _ ⟨a,ha,b,hb,rfl⟩
    by_cases he : a+b*z=0
    · exact ⟨0,K.zero_mem,0,K.zero_mem,by rw [he,inv_zero]; ring⟩
    have hc : a+(-b)*z ≠ 0 := by
      intro h
      obtain ⟨h₁,h₂⟩ := independence hn ha (K.neg_mem hb) h
      exact he (by rw [h₁,neg_eq_zero.mp h₂]; ring)
    have hm : a^2-b^2*z^2 ∈ K :=
      K.sub_mem (pow_mem ha 2) (K.mul_mem (pow_mem hb 2) hs)
    have hd : a^2-b^2*z^2 ≠ 0 := by
      rw [show a^2-b^2*z^2 = (a+b*z)*(a+(-b)*z) by ring]
      exact mul_ne_zero he hc
    refine ⟨_,K.div_mem ha hm,_,K.div_mem (K.neg_mem hb) hm,?_⟩
    field_simp
    <;> ring
  · rintro _ _ _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨_,K.add_mem (K.mul_mem ha hc) (K.mul_mem (K.mul_mem hb hd) hs),
      _,K.add_mem (K.mul_mem ha hd) (K.mul_mem hb hc),by ring⟩

theorem descend (hs : z^2 ∈ K) (hn : z ∉ K) {x : L} (hx : x ∈ ext K z) (h2 : x^2 ∈ K) :
    x ∈ K ∨ x*z ∈ K := by
  obtain ⟨a,ha,b,hb,rfl⟩ := expand hs hn hx
  have h0 := independence hn
    (K.sub_mem (K.add_mem (pow_mem ha 2) (K.mul_mem (pow_mem hb 2) hs)) h2)
    (K.mul_mem (K.add_mem ha ha) hb) (by ring)
  rcases mul_eq_zero.mp h0.2 with h | h
  · have h2' : (2:L) ≠ 0 := by
      simpa only [map_ofNat] using (map_ne_zero (algebraMap ℚ L)).mpr (by norm_num : (2:ℚ) ≠ 0)
    have e := (mul_eq_zero.mp ((two_mul a).trans h)).resolve_left h2'
    right
    rw [e,zero_add,mul_assoc,← pow_two]
    exact K.mul_mem hb hs
  · left; simpa [h] using ha

def pairMap (K : IntermediateField ℚ L) (z : L) : (K × K) →ₗ[ℚ] ext K z where
  toFun p := ⟨(p.1:L)+(p.2:L)*z,(ext K z).add_mem (below K z p.1.2)
    ((ext K z).mul_mem (below K z p.2.2) (root K z))⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    change ((a.1:L)+b.1)+((a.2:L)+b.2)*z = ((a.1:L)+a.2*z)+((b.1:L)+b.2*z)
    ring
  map_smul' := by
    intro r a
    apply Subtype.ext
    change (r • (a.1:L))+(r • (a.2:L))*z = r • ((a.1:L)+a.2*z)
    simp only [Algebra.smul_def]
    ring

theorem doubles [FiniteDimensional ℚ K] (hs : z^2 ∈ K) (hn : z ∉ K) :
    finrank ℚ (ext K z) = finrank ℚ K + finrank ℚ K := by
  have hb : Function.Bijective (pairMap K z) := by
    constructor
    · intro a b h
      have he : (a.1:L)+a.2*z = (b.1:L)+b.2*z := congrArg Subtype.val h
      obtain ⟨h₁,h₂⟩ := independence hn (K.sub_mem a.1.2 b.1.2)
        (K.sub_mem a.2.2 b.2.2) (by linear_combination he)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h₁)) (Subtype.ext (sub_eq_zero.mp h₂))
    · intro y
      obtain ⟨a,ha,b,hb,h⟩ := expand hs hn y.property
      exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext h.symm⟩
  rw [← (LinearEquiv.ofBijective (pairMap K z) hb).finrank_eq, Module.finrank_prod]

end
#print axioms doubles
end Seven.Radicals
