import Network.AlignFano
import Mathlib.LinearAlgebra.Projection
namespace Network.Align
open Module Submodule Finset
variable {K E : Type*} [Ring K] [AddCommGroup E] [Module K E]

/-- The direct summand and projectivity properties used from regular rings. -/
structure Splits (K E : Type*) [Ring K] [AddCommGroup E] [Module K E] : Prop where
  summand : ∀ U : Submodule K E, U.FG → ∃ A, IsCompl A U
  section_of_surj : ∀ W Q : Submodule K E, Q.FG → ∀ f : W →ₗ[K] Q,
    Function.Surjective f → ∃ g : Q →ₗ[K] W, ∀ x, f (g x) = x

variable {D : Dimension K E} (sp : Splits K E)
private theorem quotient_disjoint (U P Q : Submodule K E) (p : E →ₗ[K] E) (hk : p.ker = U) (h : Disjoint P (U ⊔ Q)) :
    Disjoint (P.map p) (Q.map p) := by
  apply Submodule.disjoint_def.mpr
  rintro z ⟨p, hp, rfl⟩ ⟨q,hq,he⟩
  have huv : p-q ∈ U := by rw [← hk, LinearMap.mem_ker, map_sub, he, sub_self]
  have hp' : p ∈ U ⊔ Q := mem_sup.mpr ⟨p-q,huv,q,hq,sub_add_cancel ..⟩
  rw [Submodule.disjoint_def.mp h p hp hp', map_zero]

private theorem quotient_rank (U P : Submodule K E) (p : E →ₗ[K] E) (hk : p.ker = U) (h : Disjoint P U) :
    D.dim P ≤ D.dim (P.map p) := by
  let f := (p.comp P.subtype)
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have h0 : p x.val = 0 := LinearMap.mem_ker.mp hx
    have hx' : x.val ∈ U := by rwa [← hk, LinearMap.mem_ker]
    exact (Submodule.mem_bot (R := K)).mpr (eq_zero_of_coe_mem_of_disjoint h hx')
  rw [show P.map p = LinearMap.range f by simp [f, LinearMap.range_comp]]
  exact D.embed _ _ (LinearEquiv.ofInjective f hf).toLinearMap (LinearEquiv.ofInjective f hf).injective

private theorem map_finset_sup {ι : Type*} {M M' : Type*}
    [AddCommGroup M] [AddCommGroup M'] [Module K M] [Module K M']
    (f : M →ₗ[K] M') (s : Finset ι) (P : ι → Submodule K M) :
    (s.sup P).map f = s.sup (fun i => (P i).map f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sup_insert, Finset.sup_insert, Submodule.map_sup, ih]


include sp in
theorem lift_image (U W : Submodule K E) (hw : W.FG)
    (p : E →ₗ[K] E) (hk : p.ker = U) :
    ∃ Y : Submodule K E, Y.FG ∧ Y ≤ W ∧ Disjoint Y U ∧ D.dim (W.map p) ≤ D.dim Y := by
  let Q := W.map p
  let f : W →ₗ[K] Q := (p.comp W.subtype).codRestrict Q
    (fun x => ⟨x.val,x.property,rfl⟩)
  have hf : Function.Surjective f := by
    rintro ⟨z, x, hx, rfl⟩
    exact ⟨⟨x,hx⟩, rfl⟩
  obtain ⟨g,hg⟩ := sp.section_of_surj W Q (hw.map p) f hf
  let l := W.subtype.comp g
  have hl (x : Q) : p (l x) = x.val := congrArg Subtype.val (hg x)
  have hi : Function.Injective l := by
    intro x y h
    exact Subtype.ext (by rw [← hl, ← hl, h])
  have hq : (⊤ : Submodule K Q).FG := by
    let : Module.Finite K Q := .of_fg (hw.map p)
    exact Module.Finite.fg_top
  refine ⟨LinearMap.range l, by simpa using hq.map l, ?_, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (g x).property
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    rw [← hk, LinearMap.mem_ker, hl] at hx
    rw [show x = 0 from Subtype.ext hx, map_zero]
  · exact D.embed Q _ (LinearEquiv.ofInjective l hi).toLinearMap (LinearEquiv.ofInjective l hi).injective

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
include sp in
theorem lex {S : SideGraph V} {T : SideGraph W} {d e : ℝ} {B : Submodule K E}
    (hself : ∀ i, i ∉ S i) (F : Diagram D (lexSide S T) d B)
    (lower : ∀ Q, Diagram D T d Q → e ≤ D.dim Q) :
    Nonempty (Diagram D S e B) := by
  classical
  let C (i : V) := univ.sup (fun k : W => F.image (i,k))
  let U (i : V) := (interference S i).sup C
  have hc (i) : (C i).FG := fg_finset_sup _ _ (fun k _ => F.fg (i,k))
  have one (i : V) : ∃ Y : Submodule K E, Y.FG ∧ Y ≤ C i ∧ Disjoint Y (U i) ∧ e ≤ D.dim Y := by
    obtain ⟨A,ha⟩ := sp.summand (U i) (fg_finset_sup _ _ fun j _ => hc j)
    let p := A.projection (U i) ha
    have hk : p.ker = U i := ker_projection ha
    obtain ⟨Y,hY,hcY,hU,hd⟩ := lift_image (D := D) sp _ _ (hc i) p hk
    refine ⟨Y,hY,hcY,hU, le_trans (lower _ ?_) hd⟩
    let Q := (C i).map p
    let I (j : W) := (interference T j).sup fun k => F.image (i,k)
    let H (j : W) := (F.image (i,j)).map p
    have hH (j : W) : H j ≤ Q :=
      Submodule.map_mono (le_sup (f := fun k : W => F.image (i,k)) (mem_univ j))
    have h_outer (j : W) : U i ≤ (interference (lexSide S T) (i,j)).sup F.image := by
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
    refine ⟨H,hH,fun j => (F.fg (i,j)).map p,fun j => ?_,fun j => ?_⟩
    · exact (F.ranks (i,j)).trans (quotient_rank _ _ p hk
        ((F.disjoint_interference (i,j)).mono_right (h_outer j)))
    · have hdj := quotient_disjoint _ _ (I j) p hk ((F.disjoint_interference (i,j)).mono_right
        (sup_le (h_outer j) (h_inner j)))
      unfold I at hdj
      rw [map_finset_sup] at hdj
      exact hdj
  choose H hfg hH hdis hrank using one
  refine ⟨⟨H,fun i => (hH i).trans (Finset.sup_le fun j _ => F.inside (i,j)),
    hfg, hrank, fun i => (hdis i).mono_right ?_⟩⟩
  exact Finset.sup_le fun j hj => (hH j).trans (le_sup hj)

theorem fanoPower_self (q : ℕ) : ∀ i, i ∉ fanoPower q i := by
  induction q with
  | zero => intro i; simp [fanoPower]
  | succ q ih =>
    rintro ⟨i,j⟩
    change (i,j) ∉ lexSide fanoSide (fanoPower q) (i,j)
    have h : i ∉ fanoSide i := by simp [fanoSide]
    simp [h, ih j]

include sp in
theorem power_lower (q : ℕ) {d : ℝ} {B : Submodule K E}
    (F : Diagram D (fanoPower q) d B) : ((58 : ℝ)/19)^q * d ≤ D.dim B := by
  induction q generalizing B with
  | zero =>
    rw [pow_zero, one_mul]
    exact (F.ranks ()).trans (D.mono (F.inside ()))
  | succ q ih =>
    change Diagram D (lexSide fanoSide (fanoPower q)) d B at F
    obtain ⟨G⟩ := lex sp (fun i => by simp [fanoSide]) F (fun _ f => ih f)
    rw [pow_succ]
    linarith only [fano_margin G]

#print axioms power_lower
end Network.Align