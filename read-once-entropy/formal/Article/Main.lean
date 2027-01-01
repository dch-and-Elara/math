import Article.Pairs
import Article.Global

namespace ReadOnce
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 850000

theorem dyadic (m : ℕ) (j : ℕ) (hj : j < 2^m) : ((2*j+1:ℝ) / 2^(m+1)) ∈ means := by
  induction m generalizing j with
  | zero =>
    have e : j=0 := by rw [pow_zero] at hj;omega
    subst j
    exact ⟨_,_,AndOr.bit,by norm_num [avg_leaf]⟩
  | succ m ih =>
    by_cases h : j < 2^m
    · obtain ⟨A,f,hf,e⟩ := ih j h
      refine ⟨_,_,hf.and .bit,?_⟩
      rw [avg_mul,e,avg_leaf,pow_succ _ (m+1)]
      ring
    let k := j-2^m
    rw [pow_succ] at hj
    obtain ⟨A,f,hf,e⟩ := ih k (by unfold k;omega)
    refine ⟨_,_,hf.or .bit,?_⟩
    have eq : (j:ℝ) = k+2^m := by exact_mod_cast (show j=k+2^m by unfold k;omega)
    rw [either,avg_neg,avg_mul,avg_neg,avg_neg,avg_leaf,e,eq,pow_succ _ (m+1),pow_succ]
    field_simp
    ring

/-- Literal restrictions on the smaller cube of remaining bits. -/
def literal : Set ℝ := {d | ∃ (A : Cube) (f : Func A) (i : A.I) (B : Cube) (c : Cut A i B),
  Read f ∧ 0 < inf f i ∧
  (spectral f - (spectral (c.slice f false) + spectral (c.slice f true))/2) / inf f i = d}

theorem same_ratios : literal = ratios := by
  ext d
  constructor
  · rintro ⟨A,f,i,B,c,h,p,rfl⟩
    exact ⟨A,f,i,h,p,by rw [ratio,loss,c.restricted_spectrum,c.restricted_spectrum]⟩
  rintro ⟨A,f,i,h,p,rfl⟩
  obtain ⟨B,c,_⟩ := Cut.exists_cut h i
  exact ⟨A,f,i,B,c,h,p,by rw [ratio,loss,c.restricted_spectrum,c.restricted_spectrum]⟩

theorem local_sharp : IsLUB literal (Real.pi^2/2) ∧
    sSup literal = Real.pi^2/2 ∧ Real.pi^2/2 ∉ literal := by
  rw [same_ratios]
  exact ⟨sharp_constant.1,sharp_constant.1.sSup_eq,sharp_constant.2.2⟩

/-- A sequence of finite formulas, with one marked active leaf each.
Every connective in this lower bound is a binary AND or OR. -/
theorem sharp_sequence :
    ∃ (A : ℕ → Cube) (f : ∀ m, Func (A m)) (i : ∀ m,(A m).I),
      (∀ m, AndOr (f m) ∧ 0 < inf (f m) (i m)) ∧
      Tendsto (fun m => ratio (f m) (i m)) atTop (𝓝 (Real.pi^2/2)) ∧
      Tendsto (fun m => inf (f m) (i m)) atTop (𝓝 0) := by
  have mem : cap ∈ closure pureRatios := by
    rw [Metric.mem_closure_iff]
    intro ε he
    have ex : ∃ r ∈ pureRatios, cap - ε < r := by
      by_contra! h
      exact (not_le.mpr (sub_lt_self cap he)) (sharp_constant.2.1.2
        (show cap - ε ∈ upperBounds pureRatios from fun _ hr => h _ hr))
    obtain ⟨r,hr,le⟩ := ex
    exact ⟨r,hr,by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (strict (pure_subset hr)))];linarith⟩
  obtain ⟨r,hr,t⟩ := mem_closure_iff_seq_limit.mp mem
  change ∀ m, ∃ (A : Cube) (f : Func A) (i : A.I), AndOr f ∧ 0 < inf f i ∧ ratio f i = r m at hr
  choose A f i h p eq using hr
  have e : Tendsto (fun m => ratio (f m) (i m)) atTop (𝓝 cap) := by
    rw [show (fun m => ratio (f m) (i m)) = r from funext eq]
    exact t
  exact ⟨A,f,i,fun m => ⟨h m,p m⟩,e,vanishing (fun m => (h m).read) e⟩

#print axioms local_sharp
#print axioms sharp_sequence
end
end ReadOnce
