import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Module
import Mathlib.Basic.Real.Basic

import Network.FanoLinear
import Mathlib.Tactic.Linarith

namespace Network.Align

open Module Submodule

variable {K E : Type*} [Ring K] [AddCommGroup E] [Module K E]  
/-- Dimension of submodules, with additivity and monotonicity under embeddings. -/
structure Dimension (K E : Type*) [Ring K] [AddCommGroup E] [Module K E] where
  dim : Submodule K E → ℝ
  bot : dim ⊥ = 0
  modular : ∀ X Y, dim (X ⊔ Y) + dim (X ⊓ Y) = dim X + dim Y
  embed : ∀ X Y : Submodule K E, ∀ f : X →ₗ[K] Y, Function.Injective f → dim X ≤ dim Y
  prod : ∀ X Y Z T : Submodule K E, ∀ f : X × Y × Z →ₗ[K] T, Function.Injective f →
    dim X + (dim Y + dim Z) ≤ dim T
  noTwo : ∀ x : E, x + x = 0 → x = 0

variable (D : Dimension K E)

theorem Dimension.mono {A B : Submodule K E} (h : A ≤ B) : D.dim A ≤ D.dim B :=
  D.embed _ _ (Submodule.inclusion h) (Submodule.inclusion_injective h)


private def tripleSum (A B C : Submodule K E) : A × B × C →ₗ[K] E where
  toFun u := u.1.val + (u.2.1.val + u.2.2.val)
  map_add' u v := by simp; abel
  map_smul' a u := by simp [smul_add]

private theorem tripleSum_injective (A B C : Submodule K E)
    (hA : Disjoint A (B ⊔ C)) (hBC : Disjoint B C) :
    Function.Injective (tripleSum A B C) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  have hzero : x.1.val + (x.2.1.val + x.2.2.val) = 0 := LinearMap.mem_ker.mp hx
  obtain ⟨h1,h23⟩ := disjoint_iff_add_eq_zero.mp hA x.1.property
    (Submodule.add_mem (B ⊔ C) (mem_sup_left x.2.1.property) (mem_sup_right x.2.2.property)) hzero
  obtain ⟨h2,h3⟩ := disjoint_iff_add_eq_zero.mp hBC x.2.1.property x.2.2.property h23
  exact (Submodule.mem_bot (R := K)).mpr
    (Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3)))

set_option maxHeartbeats 1800000 in
/-- The three two-coordinate projections of the common line give three disjoint
    copies of that line inside the sum of the trimmed pair spaces. -/
theorem fano_projected_dimension (A B C P Q R W : Submodule K E)
    (hA : Disjoint A (B ⊔ C)) (hBC : Disjoint B C)
    (hP : P ≤ A ⊔ B) (hQ : Q ≤ B ⊔ C) (hR : R ≤ A ⊔ C)
    (hWP : W ≤ C ⊔ P) (hWQ : W ≤ A ⊔ Q) (hWR : W ≤ B ⊔ R)
    (hPA : Disjoint P A) (hPB : Disjoint P B) (hQB : Disjoint Q B)
    (hWC : Disjoint W C) :
    3 * D.dim W ≤ D.dim (P ⊔ (Q ⊔ R) : Submodule K E) := by
  let F := tripleSum A B C
  have hF := tripleSum_injective A B C hA hBC
  let U := W.comap F
  let F' : U →ₗ[K] W := F.restrict (fun u hu => hu)
  have hF' : Function.Bijective F' := by
    constructor
    · intro u v hv
      exact Subtype.ext (hF (congrArg Subtype.val hv))
    · intro w
      have hw : w.val ∈ A ⊔ (B ⊔ C) := by
        have hinc : C ⊔ P ≤ A ⊔ (B ⊔ C) := sup_le
          (le_sup_right.trans le_sup_right)
          (hP.trans (sup_le le_sup_left (le_sup_left.trans le_sup_right)))
        exact hinc (hWP w.property)
      obtain ⟨a, ha, bc, hbc, h⟩ := mem_sup.mp hw
      obtain ⟨b, hb, c, hc, rfl⟩ := mem_sup.mp hbc
      let u : A × B × C := (⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩)
      have he : F u = w.val := h
      have hu : u ∈ U := by
        change F u ∈ W
        rw [he]
        exact w.property
      exact ⟨⟨u, hu⟩, Subtype.ext he⟩
  let a (u : U) : A := u.val.1
  let b (u : U) : B := u.val.2.1
  let c (u : U) : C := u.val.2.2
  have hpairP (u : U) : (a u : E) + b u ∈ P := by
    obtain ⟨wC, hwC, wP, hwP, he⟩ := mem_sup.mp (hWP u.property)
    obtain ⟨x, hx, y, hy, heP⟩ := mem_sup.mp (hP hwP)
    let v : A × B × C := (⟨x,hx⟩, ⟨y,hy⟩, ⟨wC,hwC⟩)
    have hEq : F v = F u.val := by
      change x + (y + wC) = _
      rw [← he, ← heP]
      abel
    have heq := hF hEq
    change (u.val.1 : E) + u.val.2.1 ∈ P
    rw [← heq]
    exact heP.symm ▸ hwP
  have hpairQ (u : U) : (b u : E) + c u ∈ Q := by
    obtain ⟨wA, hwA, wQ, hwQ, he⟩ := mem_sup.mp (hWQ u.property)
    obtain ⟨y, hy, z, hz, heQ⟩ := mem_sup.mp (hQ hwQ)
    let v : A × B × C := (⟨wA,hwA⟩, ⟨y,hy⟩, ⟨z,hz⟩)
    have hEq : F v = F u.val := by
      change wA + (y + z) = _
      rw [heQ, he]
    have heq := hF hEq
    change (u.val.2.1 : E) + u.val.2.2 ∈ Q
    rw [← heq]
    exact heQ.symm ▸ hwQ
  have hpairR (u : U) : (a u : E) + c u ∈ R := by
    obtain ⟨wB, hwB, wR, hwR, he⟩ := mem_sup.mp (hWR u.property)
    obtain ⟨x, hx, z, hz, heR⟩ := mem_sup.mp (hR hwR)
    let v : A × B × C := (⟨x,hx⟩, ⟨wB,hwB⟩, ⟨z,hz⟩)
    have hEq : F v = F u.val := by
      change x + (wB + z) = _
      rw [← he, ← heR]
      abel
    have heq := hF hEq
    change (u.val.1 : E) + u.val.2.2 ∈ R
    rw [← heq]
    exact heR.symm ▸ hwR
  have hkerA (u : U) (ha : a u = 0) : u = 0 := by
    have hbP := hpairP u
    rw [ha, coe_zero, zero_add] at hbP
    have hb : b u = 0 := eq_zero_of_coe_mem_of_disjoint hPB.symm hbP
    have hmem : F u.val ∈ W := u.property
    change (a u : E) + ((b u : E) + c u) ∈ W at hmem
    rw [ha, hb, coe_zero, coe_zero, zero_add, zero_add] at hmem
    have hc : c u = 0 := eq_zero_of_coe_mem_of_disjoint hWC.symm hmem
    exact Subtype.ext (Prod.ext ha (Prod.ext hb hc))
  have hkerB (u : U) (hb : b u = 0) : u = 0 := by
    have haP := hpairP u
    rw [hb, coe_zero, add_zero] at haP
    exact hkerA u (eq_zero_of_coe_mem_of_disjoint hPA.symm haP)
  have hkerC (u : U) (hc : c u = 0) : u = 0 := by
    have hbQ := hpairQ u
    rw [hc, coe_zero, add_zero] at hbQ
    exact hkerB u (eq_zero_of_coe_mem_of_disjoint hQB.symm hbQ)
  let G : U × U × U →ₗ[K] A × B × C :=
    { toFun x := (a x.1 + a x.2.2, b x.1 + b x.2.1, c x.2.1 + c x.2.2)
      map_add' x y := by
        apply Prod.ext
        · change (a x.1 + a y.1) + (a x.2.2 + a y.2.2) =
            (a x.1 + a x.2.2) + (a y.1 + a y.2.2)
          abel
        · apply Prod.ext
          · change (b x.1 + b y.1) + (b x.2.1 + b y.2.1) =
              (b x.1 + b x.2.1) + (b y.1 + b y.2.1)
            abel
          · change (c x.2.1 + c y.2.1) + (c x.2.2 + c y.2.2) =
              (c x.2.1 + c x.2.2) + (c y.2.1 + c y.2.2)
            abel
      map_smul' r x := by
        apply Prod.ext
        · change r • a x.1 + r • a x.2.2 = r • (a x.1 + a x.2.2)
          exact (smul_add ..).symm
        · apply Prod.ext
          · change r • b x.1 + r • b x.2.1 = r • (b x.1 + b x.2.1)
            exact (smul_add ..).symm
          · change r • c x.2.1 + r • c x.2.2 = r • (c x.2.1 + c x.2.2)
            exact (smul_add ..).symm }
  have hG : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    rintro ⟨u,v,w⟩ h
    have he := LinearMap.mem_ker.mp h
    have h1 : a u + a w = 0 := congrArg Prod.fst he
    have h2 : b u + b v = 0 := congrArg (fun x => x.2.1) he
    have h3 : c v + c w = 0 := congrArg (fun x => x.2.2) he
    have hwu : w + u = 0 := hkerA _ (by change a w + a u = 0; rwa [add_comm])
    have hvu : v + u = 0 := hkerB _ (by change b v + b u = 0; rwa [add_comm])
    have hvw : v + w = 0 := hkerC _ h3
    have hwe : w = -u := eq_neg_of_add_eq_zero_left hwu
    have hve : v = -u := eq_neg_of_add_eq_zero_left hvu
    rw [hwe, hve, ← neg_add, neg_eq_zero] at hvw
    have hu : u = 0 := hF'.1 (by
      rw [map_zero]
      apply Subtype.ext
      exact D.noTwo _ (by rw [← Submodule.coe_add, ← map_add, hvw, map_zero, coe_zero]))
    exact (Submodule.mem_bot (R := K)).mpr
      (Prod.ext hu (Prod.ext (by simp [hve,hu]) (by simp [hwe,hu])))
  have hmem (x : U × U × U) : F (G x) ∈ P ⊔ (Q ⊔ R) := by
    have he : F (G x) =
        ((a x.1 : E) + b x.1) + (((b x.2.1 : E) + c x.2.1) + ((a x.2.2 : E) + c x.2.2)) := by
      simp [F, G, tripleSum]
      abel
    rw [he]
    exact mem_sup.mpr ⟨_,hpairP _,_,mem_sup.mpr ⟨_,hpairQ _,_,hpairR _,rfl⟩,rfl⟩
  let H := (F.comp G).codRestrict (P ⊔ (Q ⊔ R)) hmem
  have hH : Function.Injective H := fun u v h => hG (hF (congrArg Subtype.val h))
  let e := (LinearEquiv.ofBijective F' hF').symm
  let g := e.prodCongr (e.prodCongr e)
  have hh := D.prod W W W _ (H.comp g.toLinearMap) (hH.comp g.injective)
  linarith only [hh]

#print axioms fano_projected_dimension
end Network.Align
