import OddWheelActualK4
import Article.Score

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

abbrev κ₀ := MFS.OddWheelCurvature.K0

theorem interval : (4:ℝ)/3 < κ₀ ∧ κ₀ < 7/5 := by
  have d : 0 < 2*Real.log (3/2) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  unfold κ₀ MFS.OddWheelCurvature.K0
  rw [lt_div_iff₀ d,div_lt_iff₀ d]
  have l := Real.log_lt_log (show (0:ℝ)<(3/2)^8 by norm_num)
    (show (3/2:ℝ)^8 < 3^3 by norm_num)
  have u := Real.log_lt_log (show (0:ℝ)<3^5 by norm_num)
    (show (3:ℝ)^5 < (3/2)^14 by norm_num)
  rw [Real.log_pow,Real.log_pow] at l u
  norm_num at l u
  constructor <;> linarith

open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates
open MFS.OddWheelWorstRoot.Coordinates.AffineChart MFS.OddWheelRooted

theorem potts {p : Fin 3 →ℝ} (h : Prob p) :
    entropy p ≤ κ₀ * ∑ i,B (p i) := by
  obtain ⟨P,t⟩ := law_for_every_spoke_vector (r:=1) p h.1 h.2
  obtain ⟨d,r⟩ := three_original_all_laws P
  have k := (r none).2
  rw [d,(r none).1] at k
  simp only [spokeEntropy,t,MFS.OddWheelRooted.b,MFS.OddWheelRooted.f,Real.negMulLog] at k
  simpa only [B_eq,F_eq,entropy,naturalShannon,neg_mul] using k

theorem potts_le [Fintype J] {p : J→ℝ} (h : Prob p) (t : Fintype.card J≤3) :
    entropy p ≤ κ₀ * ∑ i,B (p i) := by
  let f := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin 3) by simpa using t) |>.some
  have a := potts (pushed h f)
  rw [no_loss p f (fun _ _ _ _ u => f.injective u)] at a
  have e : ∑ i,B (push p f i) = ∑ i,B (p i) := by
    rw [←sum_fiberwise univ f (fun i => B (p i))]
    apply sum_congr rfl
    intro i _
    by_cases b : ∃ j,f j=i
    · obtain ⟨j,rfl⟩ := b
      simp [push,f.injective.eq_iff,sum_filter]
    push Not at b
    simp [push,b]
  rw [←e];exact a

end
end MatchingEntropy
