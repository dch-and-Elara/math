import Network.FanoPower
import Network.FanoProjection
import Mathlib.LinearAlgebra.Pi

namespace Network

open Module Submodule Finset

/-- Ordinary linear broadcasting and actual receivers on the specified side ports. -/
structure GraphLinearIndexCode {V : Type*} (S : SideGraph V) (d b : ℕ) where
  send : (V → Block d) →ₗ[ℝ] Block b
  receive : (i : V) → Block b × ((j : S i) → Block d) →ₗ[ℝ] Block d

def GraphLinearExact {V : Type*} {S : SideGraph V} {d b : ℕ}
    (f : GraphLinearIndexCode S d b) : Prop :=
  ∀ x i, f.receive i (f.send x, fun j => x j) = x i

def interference {V : Type*} [Fintype V] [DecidableEq V] (S : SideGraph V) (i : V) : Finset V :=
  (insert i (S i))ᶜ

structure ImageDiagram {V E : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup E] [Module ℝ E] (S : SideGraph V) (d : ℕ) where
  image : V → Submodule ℝ E
  ranks : ∀ i, finrank ℝ (image i) = d
  disjoint_interference : ∀ i, Disjoint (image i) ((interference S i).sup image)

/-- An actual linear diagram gives the broadcast image spaces by sending one
    group at a time. Receiver kernels give the required disjointness. -/
noncomputable def images_of_linear_code {V : Type*} [Fintype V] [DecidableEq V]
    {S : SideGraph V} {d b : ℕ} (hself : ∀ i, i ∉ S i)
    (f : GraphLinearIndexCode S d b) (hf : GraphLinearExact f) :
    ImageDiagram (E := Block b) S d := by
  let col (i : V) : Block d →ₗ[ℝ] Block b :=
    f.send.comp (LinearMap.single ℝ (fun _ : V => Block d) i)
  let extract (i : V) : Block b →ₗ[ℝ] Block d :=
    (f.receive i).comp (LinearMap.inl ℝ _ _)
  have hpaths (i j : V) (h : j ∉ S i) (x : Block d) :
      extract i (col j x) = (LinearMap.single ℝ (fun _ : V => Block d) j x) i := by
    have hz : (fun w : S i => (LinearMap.single ℝ (fun _ : V => Block d) j x) w.val) = 0 := by
      funext w
      have hn : w.val ≠ j := fun he => h (he ▸ w.property)
      rw [LinearMap.single_apply, Pi.single_eq_of_ne hn]
      rfl
    have he := hf (LinearMap.single ℝ (fun _ : V => Block d) j x) i
    rw [hz] at he
    exact he
  have hrec (i : V) (x : Block d) : extract i (col i x) = x :=
    (hpaths i i (hself i) x).trans (by rw [LinearMap.single_apply, Pi.single_eq_same])
  refine ⟨fun i => LinearMap.range (col i), fun i => ?_, fun i => ?_⟩
  · have hi : Function.Injective (col i) := fun x y he =>
      (hrec i x).symm.trans ((congrArg (extract i) he).trans (hrec i y))
    rw [← (LinearEquiv.ofInjective (col i) hi).finrank_eq]
    simp [Block]
  · have hk : (interference S i).sup (fun j => LinearMap.range (col j)) ≤ (extract i).ker := by
      apply Finset.sup_le
      intro j hj
      have hj' : j ≠ i ∧ j ∉ S i := by simpa [interference] using hj
      rintro _ ⟨x,rfl⟩
      rw [LinearMap.mem_ker, hpaths i j hj'.2]
      rw [LinearMap.single_apply, Pi.single_eq_of_ne hj'.1.symm]
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    have hzero := LinearMap.mem_ker.mp (hk hx)
    rw [hrec] at hzero
    simp [hzero]

theorem interference_fano : interference fanoSide = fanoUnknown := by
  funext i
  fin_cases i <;> decide

private theorem fano_self_not_side : ∀ i, i ∉ fanoSide i := by decide

private theorem fano_pair_interference : ∀ i j, i ≠ j →
    j ∈ fanoUnknown i ∨ i ∈ fanoUnknown j := by decide

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 2400000 in
/-- The characteristic-zero margin `b ≥ (3 + 1/19)d`, for the actual Fano
    interference lists. The integral form avoids rounding the margin. -/
theorem fano_image_dimension_margin {d : ℕ} (F : ImageDiagram (E := E) fanoSide d) :
    58*d ≤ 19*finrank ℝ E := by
  let H := F.image
  let B := finrank ℝ E
  have hd (i : Fin 7) : finrank ℝ (H i) = d := F.ranks i
  have hdis (i : Fin 7) : Disjoint (H i) ((fanoUnknown i).sup H) := by
    simpa only [interference_fano] using F.disjoint_interference i
  have hpairs (i j : Fin 7) (hij : i ≠ j) : Disjoint (H i) (H j) := by
    rcases fano_pair_interference i j hij with h | h
    · exact (hdis i).mono_right (le_sup h)
    · exact ((hdis j).mono_right (le_sup h)).symm
  have sup_rank {X Y : Submodule ℝ E} (h : Disjoint X Y) :
      finrank ℝ (X ⊔ Y : Submodule ℝ E) = finrank ℝ X + finrank ℝ Y := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq X Y
    rwa [h.eq_bot, finrank_bot, add_zero] at he
  have hpair (i j : Fin 7) (hij : i ≠ j) : finrank ℝ (H i ⊔ H j : Submodule ℝ E) = 2*d := by
    rw [sup_rank (hpairs i j hij), hd, hd]
    omega
  have hline (i j k l : Fin 7) (he : fanoUnknown i = {j,k,l}) :
      finrank ℝ (H j ⊔ (H k ⊔ H l) : Submodule ℝ E) + d ≤ B := by
    have hx : (fanoUnknown i).sup H = H j ⊔ (H k ⊔ H l) := by
      rw [he, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
    have h0 := sup_rank (hdis i)
    rw [hx, hd] at h0
    have h1 := Submodule.finrank_le (H i ⊔ (H j ⊔ (H k ⊔ H l)) : Submodule ℝ E)
    change _ ≤ B at h1
    omega
  let P := H 3 ⊓ (H 0 ⊔ H 1)
  let Q := H 4 ⊓ (H 1 ⊔ H 2)
  let R := H 5 ⊓ (H 0 ⊔ H 2)
  have htrim (j k l : Fin 7) (hkl : k ≠ l)
      (hu : finrank ℝ (H j ⊔ (H k ⊔ H l) : Submodule ℝ E) + d ≤ B) :
      4*d ≤ finrank ℝ (H j ⊓ (H k ⊔ H l) : Submodule ℝ E) + B := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (H j) (H k ⊔ H l)
    rw [hd, hpair k l hkl] at h
    omega
  have hP := htrim 3 0 1 (by decide) (hline 5 3 0 1 (by decide))
  have hQ := htrim 4 1 2 (by decide) (hline 0 4 1 2 (by decide))
  have hR := htrim 5 0 2 (by decide) (hline 6 5 0 2 (by decide))
  have hcorner (j k : Fin 7) (hj : j ≠ k) (S : Submodule ℝ E) (hS : S ≤ H k)
      (hs : 4*d ≤ finrank ℝ S + B)
      (ht : finrank ℝ (H 6 ⊔ (H j ⊔ H k) : Submodule ℝ E) + d ≤ B) :
      7*d ≤ finrank ℝ (H 6 ⊓ (H j ⊔ S) : Submodule ℝ E) + 2*B := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq (H 6) (H j ⊔ S)
    rw [hd, sup_rank ((hpairs j k hj).mono_right hS), hd] at he
    have hle := Submodule.finrank_mono (sup_le_sup_left (sup_le_sup_left hS (H j)) (H 6))
    omega
  let WP := H 6 ⊓ (H 2 ⊔ P)
  let WQ := H 6 ⊓ (H 0 ⊔ Q)
  let WR := H 6 ⊓ (H 1 ⊔ R)
  have hWP : 7*d ≤ finrank ℝ WP + 2*B :=
    hcorner 2 3 (by decide) P inf_le_left hP (hline 1 6 2 3 (by decide))
  have hWQ : 7*d ≤ finrank ℝ WQ + 2*B :=
    hcorner 0 4 (by decide) Q inf_le_left hQ (hline 3 6 0 4 (by decide))
  have hWR : 7*d ≤ finrank ℝ WR + 2*B :=
    hcorner 1 5 (by decide) R inf_le_left hR (hline 4 6 1 5 (by decide))
  have inter_rank (X Y : Submodule ℝ E) (hx : X ≤ H 6) (hy : Y ≤ H 6) :
      finrank ℝ X + finrank ℝ Y ≤ finrank ℝ (X ⊓ Y : Submodule ℝ E) + d := by
    have hs := Submodule.finrank_mono (sup_le hx hy)
    rw [hd] at hs
    have he := Submodule.finrank_sup_add_finrank_inf_eq X Y
    omega
  let W := WP ⊓ (WQ ⊓ WR)
  have hw : 19*d ≤ finrank ℝ W + 6*B := by
    have h1 := inter_rank WQ WR inf_le_left inf_le_left
    have h2 := inter_rank WP (WQ ⊓ WR) inf_le_left (inf_le_left.trans inf_le_left)
    change finrank ℝ WP + finrank ℝ (WQ ⊓ WR : Submodule ℝ E) ≤ finrank ℝ W + d at h2
    omega
  have hin : Disjoint (H 0) (H 1 ⊔ H 2) :=
    (hdis 0).mono_right (sup_le (le_sup (by decide)) (le_sup (by decide)))
  have hprojection := fano_projected_dimension (H 0) (H 1) (H 2) P Q R W hin
    (hpairs 1 2 (by decide)) inf_le_right inf_le_right inf_le_right
    (inf_le_left.trans inf_le_right) (inf_le_right.trans (inf_le_left.trans inf_le_right))
    (inf_le_right.trans (inf_le_right.trans inf_le_right))
    ((hpairs 3 0 (by decide)).mono_left inf_le_left)
    ((hpairs 3 1 (by decide)).mono_left inf_le_left)
    ((hpairs 4 1 (by decide)).mono_left inf_le_left)
    ((hpairs 6 2 (by decide)).mono_left (inf_le_left.trans inf_le_left))
  have hfinal := hline 2 3 4 5 (by decide)
  have hfin := Submodule.finrank_mono (show P ⊔ (Q ⊔ R) ≤ H 3 ⊔ (H 4 ⊔ H 5) from
    sup_le_sup inf_le_left (sup_le_sup inf_le_left inf_le_left))
  change 58*d ≤ 19*B
  omega

theorem fano_linear_width_lower {d b : ℕ} (f : GraphLinearIndexCode fanoSide d b)
    (hf : GraphLinearExact f) : 58*d ≤ 19*b := by
  have h := fano_image_dimension_margin (images_of_linear_code fano_self_not_side f hf)
  simpa [Block, Module.finrank_pi_fintype] using h

#print axioms Network.images_of_linear_code
#print axioms Network.fano_image_dimension_margin
#print axioms Network.fano_linear_width_lower

end Network
