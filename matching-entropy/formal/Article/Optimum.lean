import Article.Quantitative
import Article.Seed

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
abbrev Ratios := {r : ℝ | ∃ x∈hull Six.states, 0<Six.W 0 x ∧ Six.D x/Six.W 0 x=r}
def C₆ : ℝ := sSup Ratios

theorem cutoff : 1/2048 ≤ Six.W 0 examplePoint := by
  by_contra! m
  have h := (tip (full_simple _) (by simp : (0:Fin 6)∈Six.verts) sample_in (by simp)).2 m.le
  have w := (div_le_iff₀ sample_ratio.1).mpr h
  rw [sample_ratio.2] at w
  exact interval.1.not_ge w

theorem maximizer : ∃ x∈hull Six.states,0<Six.W 0 x ∧ Six.D x/Six.W 0 x=C₆ ∧
    κ₀ ≤ C₆ ∧ Six.Bound 0 C₆ := by
  let T := hull Six.states ∩ {x | 1/2048 ≤ Six.W 0 x}
  have k : IsCompact T := (compact _).inter_right (isClosed_le continuous_const (Six.W_cont _))
  have a : examplePoint∈T := ⟨sample_in,cutoff⟩
  have p : ∀ x∈T,0<Six.W 0 x := fun _ b =>
    lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2048) b.2
  have g : ContinuousOn (fun x => Six.D x/Six.W 0 x) T :=
    (Six.D_cont.mono Set.inter_subset_left).div (Six.W_cont 0).continuousOn
      (fun x w => (p x w).ne')
  obtain ⟨x,b,m⟩ := k.exists_isMaxOn ⟨_,a⟩ g
  let r := Six.D x/Six.W 0 x
  have l : κ₀ ≤ r := sample_ratio.2.ge.trans (m a)
  have u : Six.Bound 0 r := by
    intro y h
    rcases le_total (Six.W 0 y) (1/2048) with t|t
    · exact ((tip (full_simple _) (by simp) h (by simp)).2 t).trans
        (mul_le_mul_of_nonneg_right (interval.1.le.trans l) (W_nn (necessary h) 0))
    have d : y∈T := ⟨h,t⟩
    exact (div_le_iff₀ (p _ d)).mp (m d)
  have w : IsGreatest Ratios r := by
    refine ⟨⟨x,b.1,p _ b,rfl⟩,?_⟩
    rintro _ ⟨y,h,k,rfl⟩
    exact (div_le_iff₀ k).mpr (u y h)
  have d : C₆=r := w.csSup_eq
  rw [d]
  exact ⟨x,b.1,p _ b,rfl,l,u⟩

def Universal (c : ℝ) := ∀ (V E : Type) [Fintype E] (G : Net V E) v,
    v∈G.verts → G.Bound v c

theorem six_vertex : (∃ x∈hull Six.states, 0<Six.W 0 x ∧ Six.D x/Six.W 0 x=C₆) ∧
    (4/3<κ₀ ∧ κ₀≤C₆ ∧ C₆≤4607/3072) ∧ IsLeast {c | Universal c} C₆ := by
  obtain ⟨x,h,p,d,l,u⟩ := maximizer
  have witness (c : ℝ) (v : Six.Bound 0 c) : C₆≤c :=
    d.ge.trans ((div_le_iff₀ p).mpr (v x h))
  refine ⟨⟨x,h,p,d⟩,⟨interval.1,l,witness _ (explicit_bound Six 0 (by simp))⟩,
    ?_,fun c a => witness c (a _ _ Six 0 (by simp))⟩
  exact fun _ _ _ G v k => extension l u G v k

theorem universal : Universal C₆ := six_vertex.2.2.1
#print axioms six_vertex

end Net

end
end MatchingEntropy
