import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Logic.Equiv.Fin.Basic

namespace Seven.Tower

noncomputable section
open Finset

private def rangePi {ι : Type} {B : ι → Type} [∀ i, AddCommGroup (B i)] (r : ℕ) :
    (nsmulAddMonoidHom (α := ∀ i, B i) r).range ≃
      (∀ i, (nsmulAddMonoidHom (α := B i) r).range) := by
  let f (x : (nsmulAddMonoidHom (α := ∀ i, B i) r).range) (i : ι) :
      (nsmulAddMonoidHom (α := B i) r).range :=
    ⟨x.1 i, by
      obtain ⟨y,hy⟩ := x.2
      exact ⟨y i, congrFun hy i⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  · intro z
    choose y hy using fun i => (z i).2
    refine ⟨⟨fun i => (z i).1, ⟨y,funext hy⟩⟩,?_⟩
    exact funext fun i => Subtype.ext rfl

private theorem rangeZModCard (d r : ℕ) (hd : d ≠ 0) :
    Nat.card (nsmulAddMonoidHom (α := ZMod d) r).range = d / d.gcd r := by
  have he : (nsmulAddMonoidHom (α := ZMod d) r).range = AddSubgroup.zmultiples (r : ZMod d) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := ZMod.intCast_surjective y
      refine ⟨a,?_⟩
      change a • (r : ZMod d) = r • (a : ZMod d)
      rw [zsmul_eq_mul,nsmul_eq_mul,mul_comm]
    · rintro ⟨a,rfl⟩
      refine ⟨(a : ZMod d),?_⟩
      change r • (a : ZMod d) = a • (r : ZMod d)
      rw [zsmul_eq_mul,nsmul_eq_mul,mul_comm]
  rw [he,Nat.card_zmultiples,ZMod.addOrderOf_coe r hd]

private theorem zmodKilled {d r : ℕ} (h : d ∣ r) (x : ZMod d) : r • x = 0 := by
  rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff r d).mpr h,zero_mul]

private theorem highestFactorCard {ι : Type} [Fintype ι] (a : ι → ℕ) (k : ℕ)
    (ha : ∀ i, a i ≤ k+1) :
    Nat.card (nsmulAddMonoidHom (α := ∀ i, ZMod (2^(a i))) (2^k)).range =
      2 ^ Fintype.card {i // a i = k+1} := by
  classical
  rw [Nat.card_congr (rangePi (B := fun i => ZMod (2^(a i))) (2^k)),Nat.card_pi]
  have hi (i : ι) : Nat.card (nsmulAddMonoidHom (α := ZMod (2^(a i))) (2^k)).range =
      if a i = k+1 then 2 else 1 := by
    rw [rangeZModCard _ _ (by positivity)]
    by_cases h : a i = k+1
    · rw [ite_eq_left h,h,Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (Nat.le_succ k)),pow_succ,mul_comm,
        Nat.mul_div_cancel _ (by positivity)]
    · have hle : a i ≤ k := by have := ha i; omega
      rw [ite_eq_right h,Nat.gcd_eq_left (Nat.pow_dvd_pow 2 hle),Nat.div_self (by positivity)]
  simp_rw [hi]
  rw [Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const,Fintype.card_subtype]

private def keepRemainder {A B R : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup R]
    (E : A ≃+ B × R) : (AddMonoidHom.fst B R |>.comp E.toAddMonoidHom).ker ≃+ R where
  toFun x := (E x.1).2
  invFun y := ⟨E.symm (0,y), by change (E (E.symm (0,y))).1 = 0; simp⟩
  left_inv x := by
    apply Subtype.ext
    apply E.injective
    rw [E.apply_symm_apply]
    exact Prod.ext (Eq.symm x.2) rfl
  right_inv y := by simp
  map_add' x y := by
    change (E (x.1+y.1)).2 = (E x.1).2+(E y.1).2
    rw [map_add]
    rfl

/-- An exponent bound and the size of the last nontrivial doubling layer
    single out exactly two cyclic factors of maximal order. -/
private theorem highestTwo {A : Type*} [AddCommGroup A] [Finite A] (k : ℕ)
    (hA : ∀ a : A, (2^(k+1) : ℕ) • a = 0)
    (hR : (nsmulAddMonoidHom (α := A) (2^k)).range ≃+ (ZMod 2 × ZMod 2)) :
    ∃ H : AddSubgroup A, (∀ h : H, (2^k : ℕ) • h = 0) ∧
      Nonempty (A ≃+ (ZMod (2^(k+1)) × ZMod (2^(k+1))) × H) := by
  classical
  obtain ⟨ι, hι, d, hd, ⟨D⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let P := D.trans (DirectSum.addEquivProd (fun i => ZMod (d i)))
  have hkilled (v : ∀ i, ZMod (d i)) : (2^(k+1) : ℕ) • v = 0 := by
    obtain ⟨x,rfl⟩ := P.surjective v
    rw [← map_nsmul,hA,map_zero]
  have hdvd (i : ι) : d i ∣ 2^(k+1) := by
    have hh := congrFun (hkilled (Pi.single i 1)) i
    have hcast : (2^(k+1) : ℕ) • (1 : ZMod (d i)) = 0 := by simpa using hh
    rw [Nat.smul_one_eq_cast,ZMod.natCast_eq_zero_iff] at hcast
    exact hcast
  choose a ha hEq using fun i => (Nat.dvd_prime_pow Nat.prime_two).mp (hdvd i)
  let P' : A ≃+ (∀ i, ZMod (2^(a i))) :=
    P.trans (AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (hEq i)).toAddEquiv)
  let I := {i // a i = k+1}
  let R := ∀ i : {i // a i ≠ k+1}, ZMod (2^(a i.1))
  have hmap := P'.map_range_nsmulAddMonoidHom (2^k)
  let Q := ((nsmulAddMonoidHom (α := A) (2^k)).range.equivMapOfInjective
    P'.toAddMonoidHom P'.injective).trans (AddEquiv.addSubgroupCongr hmap)
  have htwo : Fintype.card I = 2 := by
    apply Nat.pow_right_injective (show 2 ≤ (2:ℕ) from le_rfl)
    calc
      2 ^ Fintype.card I = Nat.card (nsmulAddMonoidHom (α := ∀ i, ZMod (2^(a i))) (2^k)).range :=
        (highestFactorCard a k ha).symm
      _ = Nat.card (ZMod 2 × ZMod 2) := Nat.card_congr (Q.symm.trans hR).toEquiv
      _ = 2^2 := by simp [pow_two]
  let split : (∀ i, ZMod (2^(a i))) ≃+ (∀ i : I, ZMod (2^(a i.1))) × R :=
    ⟨Equiv.piEquivPiSubtypeProd (fun i => a i = k+1) _,fun _ _ => rfl⟩
  let rename : (I → ZMod (2^(k+1))) ≃+ (Fin 2 → ZMod (2^(k+1))) :=
    ⟨Equiv.arrowCongr (Fintype.equivFinOfCardEq htwo) (Equiv.refl _),fun _ _ => rfl⟩
  let pair : (Fin 2 → ZMod (2^(k+1))) ≃+ ZMod (2^(k+1)) × ZMod (2^(k+1)) :=
    ⟨finTwoArrowEquiv _,fun _ _ => rfl⟩
  let top : (∀ i : I, ZMod (2^(a i.1))) ≃+ ZMod (2^(k+1)) × ZMod (2^(k+1)) :=
    (AddEquiv.piCongrRight fun i : I => (ZMod.ringEquivCongr (congrArg (2^·) i.2)).toAddEquiv).trans
      (rename.trans pair)
  let E := P'.trans (split.trans (top.prodCongr (AddEquiv.refl R)))
  let H := (AddMonoidHom.fst _ R |>.comp E.toAddMonoidHom).ker
  let ER : H ≃+ R := keepRemainder E
  refine ⟨H,fun h => ER.injective ?_,⟨E.trans ((AddEquiv.refl _).prodCongr ER.symm)⟩⟩
  rw [map_nsmul,map_zero]
  funext i
  have hi : a i.1 ≤ k := by have := ha i.1; have := i.2; omega
  exact zmodKilled (Nat.pow_dvd_pow 2 hi) (ER h i)

/-- In the tower normalization the two top cyclic factors have order `2^(m+4)`.
    The complementary subgroup is killed by the preceding power of two. -/
theorem highest_two_cyclic_factors {A : Type*} [AddCommGroup A] [Finite A] (m : ℕ)
    (hA : ∀ a : A, (2^(m+4) : ℕ) • a = 0)
    (hR : (nsmulAddMonoidHom (α := A) (2^(m+3))).range ≃+ (ZMod 2 × ZMod 2)) :
    ∃ H : AddSubgroup A, (∀ h : H, (2^(m+3) : ℕ) • h = 0) ∧
      Nonempty (A ≃+ (ZMod (2^(m+4)) × ZMod (2^(m+4))) × H) :=
  highestTwo (m+3) hA hR

#print axioms highest_two_cyclic_factors

end
end Seven.Tower
