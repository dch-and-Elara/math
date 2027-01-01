import Article.FourFace

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
abbrev Six := full 6

def fixed : Edge 6 := {4,5}
def triples : Fin 3→Finset (Edge 6) :=
  ![{fixed,{0,1},{2,3}},{fixed,{0,2},{1,3}},{fixed,{0,3},{1,2}}]

theorem count_by {V E : Type} (G : Net V E) (v : V) (M : Finset E) (p : E→Prop) [DecidablePred p] (a : ∀ e,e∈G.star v↔p e) : (M∩G.star v).card = (M.filter p).card := by
  rw [←filter_mem_eq_inter,filter_congr (q:=p) (fun e _ => a e)]

theorem triples_ok (i) : triples i∈Six.states := by
  rw [state]
  constructor
  · intro e he
    rw [full_live]
    fin_cases i <;> simp [triples] at he <;>
      rcases he with rfl|rfl|rfl <;> decide +kernel
  intro v _
  rw [count_by Six v (triples i) (fun e => e.card=2 ∧ v∈e) (fun e => full_star)]
  fin_cases i <;> fin_cases v <;> decide +kernel

def three (i : Fin 3) : Six.states := ⟨triples i,triples_ok i⟩
theorem three_inj : Function.Injective three := by
  intro i j e
  have u : triples i = triples j := congrArg Subtype.val e
  have m : ∀ i j, triples i = triples j → i=j := by decide +kernel
  exact m i j u

def flat (_ : Fin 3) : ℝ := 1/3
def exampleLaw := push flat three
def examplePoint := mean Six.states exampleLaw

theorem flat_ok : Prob flat := by
  refine ⟨by intro;simp [flat],?_⟩
  norm_num [flat]

theorem sample_in : examplePoint∈hull Six.states := ⟨_,pushed flat_ok _,rfl⟩

theorem sample_value :
    Six.D examplePoint=Real.log 3 ∧ Six.W 0 examplePoint=2*Real.log (3/2) := by
  have p := pushed flat_ok three
  have k : mean Six.states (push flat three) fixed=1 := by
    rw [point,push_sum flat three (fun j => coord j.val fixed)]
    have d (i) : coord (three i).val fixed = 1 := by
      refine ite_eq_left ?_
      change fixed∈triples i
      fin_cases i <;> decide +kernel
    simp only [d,mul_one,flat_ok.total]
  have r : fixed∉Six.star 0 := by simp [Six,fixed]
  obtain ⟨d,m⟩ := face_values (full_simple _) (by simp) p k (by simp) r
  unfold examplePoint exampleLaw
  rw [d,m,no_loss flat three (fun _ _ _ _ => fun u => three_inj u),
    push_entries flat three_inj b0]
  change ∑ i,F (flat i)=_ ∧ _
  simp only [B_eq,flat,F_eq,one_div,Real.log_inv,
    show (1:ℝ)-(3:ℝ)⁻¹=(3/2:ℝ)⁻¹ by norm_num,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num; constructor <;> ring

theorem sample_ratio : 0<Six.W 0 examplePoint ∧ Six.D examplePoint/Six.W 0 examplePoint=κ₀ := by
  rw [sample_value.1,sample_value.2]
  exact ⟨mul_pos (by norm_num) (Real.log_pos (by norm_num)),rfl⟩
end Net

end
end MatchingEntropy
