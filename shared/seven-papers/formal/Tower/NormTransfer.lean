import Tower.NormBranch
import Tower.NormAdjoint
import Tower.NormProduct
import Tower.NormPlaces

namespace Seven.Tower.Norm
open Primes
noncomputable section
attribute [local instance] Primes.Data.normNumberField

/-- The global Kummer sequence of one isogeny. Its source consists of
points modulo the image; the target is the Sha kernel, not the whole Sha. -/
structure Exact {X Y S T : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup S] [AddCommGroup T] (g : X →+ Y) (f : S →+ T) where
  Sel : Type
  grp : AddCommGroup Sel
  fin : Finite Sel
  δ : (Y ⧸ g.range) →+ Sel
  ρ : Sel →+ f.ker
  inj : Function.Injective δ
  onto : Function.Surjective ρ
  exactness : δ.range = ρ.ker

attribute [instance] Exact.grp Exact.fin

theorem Exact.size {X Y S T : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup S] [AddCommGroup T] {g : X →+ Y} {f : S →+ T} (E : Exact g f) :
    Nat.card E.Sel = g.range.index * Nat.card f.ker := by
  rw [← AddSubgroup.card_ker_mul_card_of_surjective E.onto,← E.exactness,
    Nat.card_congr (AddMonoidHom.ofInjective E.inj).symm.toEquiv]
  rfl

/-- A quadratic step. The upper group is not assumed finite. Perfect
duality is invoked only after finiteness has been established. -/
structure Step (D : Data) (n : ℕ) (V : Type) [Fintype V]
    (A B U : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup U] where
  sha : Maps A B U
  pts : Local
  branch : Branch D (n+1) pts.q
  forward : Exact pts.q.N sha.N
  backward : Exact pts.q.R sha.R
  components : Finite A → Finite B → Finite U → Pairings sha
  support : Support (D.K n) V
  places : V → Local
  volume : support.Volume places
  torsion : ∀ v, Finite (twice (places v).B).ker

namespace Step
variable {D : Data} {n : ℕ} {V : Type} [Fintype V] {A B U : Type}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup U] (S : Step D n V A B U)

/-- Bhargava--Klagsbrun--Lemke Oliver--Shnidman, Proposition 2.1,
specialized to equal global point kernel orders. The finite support must
include all places with nonunit local isogeny ratio. -/
def SelmerFormula : Prop :=
  Nat.card S.pts.q.N.ker = Nat.card S.pts.q.R.ker →
  (∏ v, Support.ratio (S.places v)) * Nat.card S.backward.Sel =
    (Nat.card S.forward.Sel : ℝ)

def pairing (a : Finite A) (b : Finite B) (u : Finite U) : Duality S.sha.N S.sha.R :=
  (S.components a b u).dual

include S in
theorem finite [Finite A] [Finite B] : Finite U := by
  have : Finite S.sha.N.ker := Finite.of_surjective S.forward.ρ S.forward.onto
  exact S.sha.N.finite_iff_finite_ker_range.mpr ⟨inferInstance,inferInstance⟩

theorem twice [Finite A] [Finite B] (t : U) :
    let Bp := S.pairing inferInstance inferInstance S.finite
    (∃ y, y+y = t) ↔ ∃ s, (∀ r ∈ S.sha.R.ker, Bp.lower s r = 1) ∧ S.sha.R s = t := by
  have := S.finite
  exact (S.pairing inferInstance inferInstance this).twice_image S.sha.rn t

theorem points_finite [Finite S.pts.A] [Finite S.pts.B] (avoid : ¬ D.good 85121) :
    Finite S.pts.U := by
  have hk : Nat.card (Norm.twice S.pts.U).ker = 2 := by
    have hn : S.pts.q.i S.branch.a ≠ 0 :=
      fun e => S.branch.nondivisible avoid (e.symm ▸ (Norm.twice S.pts.U).range.zero_mem)
    exact two_card _ hn (S.branch.two avoid)
  have hf : Finite (Norm.twice S.pts.U).ker := Nat.finite_of_card_ne_zero (hk.trans_ne (by decide))
  have le : S.pts.q.N.ker ≤ (Norm.twice S.pts.U).ker := by
    intro x hx
    have h := S.pts.q.rn x
    rw [AddMonoidHom.mem_ker.mp hx,map_zero] at h
    simpa [AddMonoidHom.mem_ker,Norm.twice,two_smul] using h.symm
  have : Finite S.pts.q.N.ker := Finite.of_injective (Set.inclusion le) (Set.inclusion_injective le)
  exact S.pts.q.N.finite_iff_finite_ker_range.mpr ⟨inferInstance,inferInstance⟩

theorem order [Finite A] [Finite B] [Finite S.pts.A] [Finite S.pts.B] (avoid : ¬ D.good 85121)
    (formula : S.SelmerFormula) (d : ℕ) (hd : 2 ≤ d)
    (indices : ∏ v, (S.places v).idx = 2^d) :
    Nat.card U = Nat.card A * Nat.card B * 2^(d-2) := by
  have := S.points_finite avoid
  have hU := S.finite
  obtain ⟨kn,kr,inorm,ires⟩ := S.branch.global_indices avoid
  have hc := formula (kn.trans kr.symm)
  rw [S.support.ratio_product S.places S.volume S.torsion,indices,S.forward.size,
    S.backward.size,ires,inorm,one_mul] at hc
  have he : 2^d * Nat.card S.sha.R.ker = 4 * Nat.card S.sha.N.ker := by exact_mod_cast hc
  have hp := (S.pairing inferInstance inferInstance hU).kernel_ratio
  rw [Nat.card_prod] at hp
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 * Nat.card S.sha.R.ker from
    Nat.mul_pos (by decide) Nat.card_pos)
  calc
    _ = (4 * Nat.card S.sha.N.ker) * (Nat.card A * Nat.card B) := by rw [mul_assoc,← hp,mul_assoc]
    _ = _ := by
      rw [← he,show 2^d = 4 * 2^(d-2) by
        rw [show 4 = (2:ℕ)^2 by decide,← pow_add,Nat.add_sub_of_le hd]]
      ac_rfl

end Step
end
#print axioms Step.points_finite
#print axioms Step.order
#print axioms Step.twice
#print axioms Step.finite
end Seven.Tower.Norm
