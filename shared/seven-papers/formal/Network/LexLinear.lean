import Network.FanoLinear
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Order.Floor.Semiring

namespace Network

open Module Submodule Finset

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem quotient_disjoint (U P Q : Submodule ℝ E) (h : Disjoint P (U ⊔ Q)) :
    Disjoint (P.map U.mkQ) (Q.map U.mkQ) := by
  apply Submodule.disjoint_def.mpr
  rintro z ⟨p, hp, rfl⟩ ⟨q,hq,he⟩
  have huv : p-q ∈ U := by rw [← U.ker_mkQ, LinearMap.mem_ker, map_sub, he, sub_self]
  have hp' : p ∈ U ⊔ Q := mem_sup.mpr ⟨p-q,huv,q,hq,sub_add_cancel ..⟩
  rw [Submodule.disjoint_def.mp h p hp hp', map_zero]

omit [FiniteDimensional ℝ E] in
private theorem quotient_rank (U P : Submodule ℝ E) (h : Disjoint P U) :
    finrank ℝ (P.map U.mkQ : Submodule ℝ (E ⧸ U)) = finrank ℝ P := by
  let f := (U.mkQ.comp P.subtype)
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have h0 : U.mkQ x.val = 0 := LinearMap.mem_ker.mp hx
    have hx' : x.val ∈ U := by rwa [← U.ker_mkQ, LinearMap.mem_ker]
    exact (Submodule.mem_bot (R := ℝ)).mpr (eq_zero_of_coe_mem_of_disjoint h hx')
  rw [show P.map U.mkQ = LinearMap.range f by simp [f, LinearMap.range_comp]]
  exact (LinearEquiv.ofInjective f hf).finrank_eq.symm

private theorem map_finset_sup {ι : Type*} {M M' : Type*}
    [AddCommGroup M] [AddCommGroup M'] [Module ℝ M] [Module ℝ M']
    (f : M →ₗ[ℝ] M') (s : Finset ι) (P : ι → Submodule ℝ M) :
    (s.sup P).map f = s.sup (fun i => (P i).map f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sup_insert, Finset.sup_insert, Submodule.map_sup, ih]

private theorem quotient_trim (U W : Submodule ℝ E) (d : ℕ)
    (h : d ≤ finrank ℝ (W.map U.mkQ : Submodule ℝ (E ⧸ U))) :
    ∃ V : Submodule ℝ E, V ≤ W ∧ Disjoint V U ∧ finrank ℝ V = d := by
  let Q := W.map U.mkQ
  have hr : finrank ℝ (Block d) ≤ finrank ℝ Q := by simpa [Block] using h
  obtain ⟨emb, hemb⟩ := finrank_le_iff_exists_linearMap.mp hr
  let f : W →ₗ[ℝ] Q := (U.mkQ.comp W.subtype).codRestrict Q
    (fun x => ⟨x.val,x.property,rfl⟩)
  have hf : Function.Surjective f := by
    rintro ⟨z, x, hx, rfl⟩
    exact ⟨⟨x,hx⟩, rfl⟩
  obtain ⟨lift, hright⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let g := W.subtype.comp (lift.comp emb)
  have heq (x : Block d) : U.mkQ (g x) = (emb x).val :=
    congrArg Subtype.val (DFunLike.congr_fun hright (emb x))
  have hg : Function.Injective g := by
    intro x y hxy
    apply hemb
    apply Subtype.ext
    rw [← heq x, ← heq y, hxy]
  refine ⟨LinearMap.range g, ?_, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (lift (emb x)).property
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    have hzero : U.mkQ (g x) = 0 := by
      rw [← LinearMap.mem_ker, U.ker_mkQ]
      exact hx
    have hxe : emb x = 0 := Subtype.ext ((heq x).symm.trans hzero)
    have hx' : x = 0 := hemb (hxe.trans (emb.map_zero).symm)
    rw [hx', map_zero]
  · rw [← (LinearEquiv.ofInjective g hg).finrank_eq]
    simp [Block]

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 2200000 in
/-- Quotienting a cluster by all unknown outer clusters preserves an inner
    image diagram inside the image of the cluster. -/
theorem lex_inner_image {S : SideGraph V} {T : SideGraph W} {d : ℕ}
    (hself : ∀ i, i ∉ S i) (F : ImageDiagram (E := E) (lexSide S T) d) (i : V) :
    let C (j : V) := univ.sup (fun k : W => F.image (j,k))
    let U := (interference S i).sup C
    Nonempty (ImageDiagram (E := C i |>.map U.mkQ) T d) := by
  let C (j : V) := univ.sup (fun k : W => F.image (j,k))
  let U := (interference S i).sup C
  let Q := (C i).map U.mkQ
  let I (j : W) := (interference T j).sup fun k => F.image (i,k)
  let H (j : W) := (F.image (i,j)).map U.mkQ
  have hH (j : W) : H j ≤ Q :=
    Submodule.map_mono (le_sup (f := fun k : W => F.image (i,k)) (mem_univ j))
  have h_outer (j : W) : U ≤ (interference (lexSide S T) (i,j)).sup F.image := by
    apply Finset.sup_le fun v hv => Finset.sup_le fun w _ => le_sup ?_
    have hu : v ≠ i ∧ v ∉ S i := by simpa [interference] using hv
    simp only [interference, mem_compl, mem_insert, mem_lexSide, Prod.mk.injEq]
    exact fun h => h.elim (fun he => hu.1 he.1)
      (fun h => h.elim hu.2 (fun he => hu.1 he.1))
  have h_inner (j : W) : I j ≤ (interference (lexSide S T) (i,j)).sup F.image := by
    apply Finset.sup_le fun w hw => le_sup ?_
    have hu : w ≠ j ∧ w ∉ T j := by simpa [interference] using hw
    simp only [interference, mem_compl, mem_insert, mem_lexSide, Prod.mk.injEq, true_and]
    exact fun h => h.elim hu.1 (fun h => h.elim (hself i) hu.2)
  refine ⟨⟨fun j => (H j).comap Q.subtype, fun j => ?_, fun j => ?_⟩⟩
  · rw [(comapSubtypeEquivOfLe (hH j)).finrank_eq, quotient_rank U _]
    · exact F.ranks (i,j)
    · exact (F.disjoint_interference (i,j)).mono_right (h_outer j)
  · have hd : Disjoint (H j) ((I j).map U.mkQ) :=
      quotient_disjoint U _ _ ((F.disjoint_interference (i,j)).mono_right
        (sup_le (h_outer j) (h_inner j)))
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have hmap : x.val ∈ (I j).map U.mkQ := by
      rw [map_finset_sup]
      have hi : (interference T j).sup (fun w => (H w).comap Q.subtype) ≤
          ((interference T j).sup H).comap Q.subtype :=
        Finset.sup_le fun w hw => Submodule.comap_mono (le_sup hw)
      exact hi hy
    exact Subtype.ext (Submodule.disjoint_def.mp hd x.val hx hmap)

/-- The outer image diagram can take any common dimension bounded by the
    quotient dimension of every cluster. -/
theorem lex_outer_image {S : SideGraph V} {T : SideGraph W} {d : ℕ}
    (F : ImageDiagram (E := E) (lexSide S T) d) (e : ℕ)
    (h : ∀ i : V, e ≤ finrank ℝ
      ((univ.sup (fun k : W => F.image (i,k))).map
        ((interference S i).sup (fun j => univ.sup fun k : W => F.image (j,k))).mkQ :
          Submodule ℝ (E ⧸ ((interference S i).sup
            (fun j => univ.sup fun k : W => F.image (j,k)))))) :
    Nonempty (ImageDiagram (E := E) S e) := by
  classical
  let C (i : V) := univ.sup (fun k : W => F.image (i,k))
  let U (i : V) := (interference S i).sup C
  choose H hH hdis hrank using fun i => quotient_trim (U i) (C i) e (h i)
  refine ⟨⟨H,hrank,fun i => (hdis i).mono_right ?_⟩⟩
  exact Finset.sup_le fun j hj => (hH j).trans (le_sup hj)

private theorem fanoPower_self (q : ℕ) : ∀ i, i ∉ fanoPower q i := by
  induction q with
  | zero => intro i; simp [fanoPower]
  | succ q ih =>
    rintro ⟨i,j⟩
    change (i,j) ∉ lexSide fanoSide (fanoPower q) (i,j)
    have h : i ∉ fanoSide i := by simp [fanoSide]
    simp [h, ih j]

theorem fanoPower_image_dimension_lower (q : ℕ) {d : ℕ}
    (F : ImageDiagram (E := E) (fanoPower q) d) :
    ((58 : ℝ)/19)^q * d ≤ finrank ℝ E := by
  induction q generalizing E d with
  | zero =>
    simp only [pow_zero, one_mul]
    exact_mod_cast ((F.ranks ()).symm.trans_le (Submodule.finrank_le (F.image ())))
  | succ q ih =>
    change ImageDiagram (E := E) (lexSide fanoSide (fanoPower q)) d at F
    let C (i : Fin 7) := univ.sup (fun k : FanoWords q => F.image (i,k))
    let U (i : Fin 7) := (interference fanoSide i).sup C
    let t := ((58 : ℝ)/19)^q * d
    let e := ⌈t⌉₊
    have he (i : Fin 7) : e ≤ finrank ℝ ((C i).map (U i).mkQ : Submodule ℝ (E ⧸ U i)) := by
      obtain ⟨G⟩ := lex_inner_image (S := fanoSide) (fun i => by simp [fanoSide]) F i
      exact Nat.ceil_le.mpr (ih G)
    obtain ⟨H⟩ := lex_outer_image F e he
    have hF := fano_image_dimension_margin H
    have hcast : (58 : ℝ)*e ≤ 19*(finrank ℝ E : ℝ) := by exact_mod_cast hF
    have hte : t ≤ (e : ℝ) := Nat.le_ceil _
    rw [pow_succ]
    change ((58 : ℝ)/19)^q * ((58 : ℝ)/19) * d ≤ _
    dsimp [t] at hte
    nlinarith

theorem fanoPower_linear_width_lower (q : ℕ) {d b : ℕ}
    (f : GraphLinearIndexCode (fanoPower q) d b) (hf : GraphLinearExact f) :
    ((58 : ℝ)/19)^q * d ≤ b := by
  simpa [Block] using
    fanoPower_image_dimension_lower q (images_of_linear_code (fanoPower_self q) f hf)

#print axioms Network.lex_inner_image
#print axioms Network.fanoPower_linear_width_lower

end Network
