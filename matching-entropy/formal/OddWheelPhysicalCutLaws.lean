import OddWheelPhysicalCutEquiv
import OddWheelCutLabelEntropy

/-! Attach the verified conditional entropy theorem to the exact physical
matching bijection, transporting actual finite laws (and not just entries
of a tentative marginal array). -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelRooted
open MFS.OddWheelCutLabelEntropy
open Finset
open scoped BigOperators
noncomputable section
variable {r : ℕ} {U : Finset (Node r)}

instance cutSideFinite : Finite (CutSide U) :=
  Finite.of_injective (fun A : CutSide U=>(A.edges,A.label))
    (fun _ _ h=>CutSide.eq_fields (congrArg Prod.fst h) (congrArg Prod.snd h))
instance cutSideFintype : Fintype (CutSide U) := Fintype.ofFinite _
instance cutParentFinite : Finite (CutParent U) :=
  Finite.of_injective (fun A : CutParent U=>(A.edges,A.label))
    (fun _ _ h=>CutParent.eq_fields (congrArg Prod.fst h) (congrArg Prod.snd h))
instance cutParentFintype : Fintype (CutParent U) := Fintype.ofFinite _

abbrev Compatible (U : Finset (Node r)) :=
  {ab : CutSide U × CutSide (other U) // ab.1.label=ab.2.label}

def pairCompatibleEquiv (U : Finset (Node r)) : CutPair U ≃ Compatible U where
  toFun P := ⟨(P.left,P.right),P.same_label⟩
  invFun h := ⟨h.val.1,h.val.2,h.property⟩
  left_inv P := by cases P; rfl
  right_inv P := by cases P; rfl

def readPhysicalWeight (w : CutParent U→ℝ) (a : CutSide U) (b : CutSide (other U)) : ℝ :=
  if h : a.label=b.label then w (gluePhysical ⟨a,b,h⟩) else 0

def writePhysicalWeight (X : CutSide U→CutSide (other U)→ℝ) (P : CutParent U) : ℝ :=
  X (splitPhysical P).left (splitPhysical P).right

theorem actual_read_write (X : CutSide U→CutSide (other U)→ℝ)
    (hs : ∀ a b,a.label≠b.label→X a b=0) :
    readPhysicalWeight (writePhysicalWeight X)=X := by
  funext a b
  by_cases h : a.label=b.label
  · rw [readPhysicalWeight,dif_pos h,writePhysicalWeight,split_glue_exact]
  · rw [readPhysicalWeight,dif_neg h,hs a b h]

theorem readPhysical_sum (w : CutParent U→ℝ) (f : ℝ→ℝ) (h0 : f 0=0) :
    (∑ a : CutSide U,∑ b : CutSide (other U),f (readPhysicalWeight w a b)) =
      ∑ P : CutParent U,f (w P) := by
  classical
  let c := fun ab : CutSide U × CutSide (other U)=>ab.1.label=ab.2.label
  let g := fun ab : CutSide U × CutSide (other U)=>f (readPhysicalWeight w ab.1 ab.2)
  let E := (physical_tight_cut_equiv U).trans (pairCompatibleEquiv U)
  have hN : (∑ ab : {x // ¬ c x},g ab.val)=0 := by
    apply Finset.sum_eq_zero
    intro ab _
    have hn : ab.val.1.label≠ab.val.2.label := ab.property
    simp [g,readPhysicalWeight,hn,h0]
  have hsum := Fintype.sum_subtype_add_sum_subtype c g
  rw [hN,add_zero] at hsum
  calc
    _ = ∑ ab : CutSide U × CutSide (other U),g ab := (Fintype.sum_prod_type g).symm
    _ = ∑ ab : Compatible U,g ab.val := hsum.symm
    _ = ∑ P : CutParent U,g (E P).val := (E.sum_comp (fun ab=>g ab.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro P _
      change f (readPhysicalWeight w (splitPhysical P).left (splitPhysical P).right)=_
      rw [readPhysicalWeight,dif_pos (splitPhysical P).same_label,show
        (⟨(splitPhysical P).left,(splitPhysical P).right,(splitPhysical P).same_label⟩ : CutPair U)=
          splitPhysical P from rfl,glue_split_exact]

structure CutLaw (U : Finset (Node r)) where
  w : CutParent U→ℝ
  nonneg : ∀ P,0≤w P
  total : ∑ P,w P=1

def physicalCutEntropy (P : CutLaw U) : ℝ := ∑ u,Real.negMulLog (P.w u)

theorem readPhysical_nonneg (P : CutLaw U) (a : CutSide U) (b : CutSide (other U)) :
    0≤readPhysicalWeight P.w a b := by
  unfold readPhysicalWeight
  split
  · exact P.nonneg _
  · exact le_rfl

theorem readPhysical_total (P : CutLaw U) :
    (∑ a,∑ b,readPhysicalWeight P.w a b)=1 := by
  exact (readPhysical_sum P.w id rfl).trans P.total

theorem readPhysical_entropy (P : CutLaw U) :
    jointEnt (readPhysicalWeight P.w)=physicalCutEntropy P :=
  readPhysical_sum P.w Real.negMulLog Real.negMulLog_zero

def realizePhysicalLaw (X : CutSide U→CutSide (other U)→ℝ) (hX : ∀ a b,0≤X a b)
    (hT : (∑ a,∑ b,X a b)=1) (hs : ∀ a b,a.label≠b.label→X a b=0) : CutLaw U where
  w := writePhysicalWeight X
  nonneg P := hX _ _
  total := by
    have h := readPhysical_sum (writePhysicalWeight X) id rfl
    rw [actual_read_write X hs] at h
    exact h.symm.trans hT

theorem physical_tight_cut_max_entropy (p : CutSide U→ℝ) (q : CutSide (other U)→ℝ)
    (w : Edge r→ℝ) (hp : ∀ a,0≤p a) (hq : ∀ b,0≤q b) (hw : ∀ e,0≤w e)
    (hl : ∀ e,band CutSide.label p e=w e) (hr : ∀ e,band CutSide.label q e=w e)
    (hT : ∑ a,p a=1) :
    IsGreatest {x : ℝ | ∃ P : CutLaw U,
      (∀ a,row (readPhysicalWeight P.w) a=p a) ∧
      (∀ b,col (readPhysicalWeight P.w) b=q b) ∧ physicalCutEntropy P=x}
      (ent p+ent q-ent w) := by
  classical
  have h := exact_cut_label_coupling (fun a : CutSide U=>a.label)
    (fun b : CutSide (other U)=>b.label) p q w hp hq hw hl hr hT
  rcases h.1 with ⟨X,hX,hSum,hR,hC,hs,hE⟩
  let P := realizePhysicalLaw X hX hSum hs
  have hRead : readPhysicalWeight P.w=X := actual_read_write X hs
  refine ⟨⟨P,?_,?_,?_⟩,?_⟩
  · rw [hRead]
    exact hR
  · rw [hRead]
    exact hC
  · rw [← readPhysical_entropy,hRead]
    exact hE
  · rintro x ⟨Q,hQ1,hQ2,rfl⟩
    rw [← readPhysical_entropy Q]
    exact h.2 ⟨readPhysicalWeight Q.w,readPhysical_nonneg Q,readPhysical_total Q,
      hQ1,hQ2,fun a b hh=>by simp [readPhysicalWeight,hh],rfl⟩

#print axioms readPhysical_sum
#print axioms readPhysical_entropy
#print axioms physical_tight_cut_max_entropy
end
end MFS.OddWheelLabelled
