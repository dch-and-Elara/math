import Network.AlignTrace
import Network.AlignMoment
import Network.AlignRows
noncomputable section
namespace Network.Align
open Finset Filter
open scoped _root_.Topology Classical
variable {V : Type} {S : SideGraph V} {α : V → ℝ} {β : ℝ}

def full (X : Widths) : Rect X X := fun _ => mask fun _ => True
theorem full_bd (X : Widths) : Bdd (full X) := ⟨1,fun _ => mask_bound _⟩
theorem full_right {X Y : Widths} (F : Rect X Y) : Rect.mul F (full X) = F := by
  funext n
  apply LinearMap.ext
  intro z
  have he : full X n z = z := by ext i; simp [full]
  exact congrArg (F n) he
theorem full_left {X Y : Widths} (F : Rect X Y) : Rect.mul (full Y) F = F := by
  funext n
  apply LinearMap.ext
  intro z
  ext i
  simp [Rect.mul,full]

variable {r : Sequence S α β} (d : Prepared r) (A : Affiliated r.X r.Y r.s)
def outside (r : Sequence S α β) (T : Finset V) : Rect r.X r.X :=
  fun n => mask fun i => r.g n i ∉ T
theorem outside_bd (T : Finset V) : Bdd (outside r T) := ⟨1,fun _ => mask_bound _⟩
theorem outside_formula (T : Finset V) :
    A.rep false false (outside r T) =
      A.rep false false (full r.X) - ∑ i ∈ T, A.rep false false (diag r i) := by
  induction T using Finset.induction_on with
  | empty =>
    have he : outside r ∅ = full r.X := by
      funext n; apply LinearMap.ext; intro z; ext j; simp [outside,full]
    rw [he,sum_empty,sub_zero]
  | insert i t hi ih =>
    have he : outside r (insert i t) = outside r t - diag r i := by
      funext n; apply LinearMap.ext; intro z; ext j
      by_cases h : r.g n j = i
      · simp [outside,diag,own,h,hi]
      · simp [outside,diag,own,h]
    rw [he,sum_insert hi]
    erw [A.sub false false _ _ (outside_bd t) (diag_bd i),ih]
    abel

variable [Fintype V]
theorem all_formula : ∑ i, A.rep false false (diag r i) = A.rep false false (full r.X) := by
  have he : outside r univ = 0 := by
    funext n; apply LinearMap.ext; intro z; ext j; simp [outside]
  have h := outside_formula A univ
  erw [he,A.zero] at h
  exact (sub_eq_zero.mp h.symm).symm

include d in
set_option maxHeartbeats 600000 in
theorem assemble (G : Chaos) (M : NormalMGF) (H : SVD) :
    Nonempty (Rows A.dim S α β) := by
  let E (i) := A.rep false false (diag r i)
  let Q := A.rep true true (full r.Y)
  let F := A.rep false true d.broadcast
  let U := A.rep false false (full r.X)
  have hd (i j : V) : E i * E j = if i = j then E i else 0 := by
    have hh := A.mul false false false _ _ (diag_bd (r := r) i) (diag_bd j)
    unfold E
    rw [← hh]
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      congr 1
      funext n; apply LinearMap.ext; intro z
      exact (mask_orth _).1 z
    · rw [ite_eq_right h,← A.zero false false]
      congr 1
      funext n; apply LinearMap.ext; intro z; ext k
      change (if r.g n k = i then (if r.g n k = j then z k else 0) else 0) = 0
      by_cases h' : r.g n k = i
      · simp [h',h]
      · simp [h']
  have hF : F*U = F :=
    (A.mul false false true _ _ d.bd (full_bd r.X)).symm.trans (congrArg _ (full_right _))
  refine ⟨⟨E,Q,F,fun i => by simpa using hd i i,fun i j h => by simpa [h] using hd i j,
    ?_,fun i => A.trace false (fun n j => r.g n j = i) _ (r.source i),?_,?_,?_,fun i => ?_⟩⟩
  · exact (A.mul true true true _ _ (full_bd r.Y) (full_bd r.Y)).symm.trans
      (congrArg _ (full_right _))
  · apply A.trace true (fun _ _ => True)
    have he (n : ℕ) : population (fun _ : r.Y.atN n => True) = size (r.Y.atN n) := by
      simp [population,size]
    change Tendsto (fun n => population (fun _ : r.Y.atN n => True) / r.s n) atTop (𝓝 β)
    simp_rw [he]
    exact r.wire
  · rw [show ∑ i, E i = U from all_formula A]
    exact hF
  · exact (A.mul false true true _ _ (full_bd r.Y) d.bd).symm.trans
      (congrArg _ (full_left _))
  · obtain ⟨y,hy⟩ := transfer d A G M H i
    have hE : E i * U = E i :=
      (A.mul false false false _ _ (diag_bd i) (full_bd r.X)).symm.trans
        (congrArg _ (full_right _))
    change E i * A.rep false false (outside r (S i)) =
      y * (F * A.rep false false (outside r (S i))) at hy
    rw [outside_formula] at hy
    change E i * (U - ∑ j ∈ S i, E j) = y * (F * (U - ∑ j ∈ S i, E j)) at hy
    rw [mul_sub,mul_sub,hE,hF,mul_sub,← mul_assoc] at hy
    refine ⟨y,E i - y*F,?_⟩
    rw [← Finset.mul_sum,sub_mul]
    exact sub_eq_iff_eq_add.mp hy |>.trans (by abel)

/-- External literature, with separate analytic, spectral and operator inputs. -/
structure Inputs : Prop where
  gaussian : Chaos
  normal : GaussianLaw
  spectral : SVD
  tracial : TracialConstruction

/-- The reindexing is chosen before the ultrafilter. Every realization of
    the affiliated algebra for these blocks gives the diagram. -/
theorem robust_subsequence (G : Chaos) (N : GaussianLaw) (H : SVD) (r : Sequence S α β) :
    ∃ j : ℕ → ℕ, ∃ hj : Tendsto j atTop atTop,
      let r' := r.sub j hj
      (∃ C, ∀ n, size (r'.X.atN n) ≤ C*r'.s n ∧ size (r'.Y.atN n) ≤ C*r'.s n) ∧
      ∀ A : Affiliated r'.X r'.Y r'.s, Nonempty (Rows A.dim S α β) := by
  obtain ⟨j,hj,⟨p⟩⟩ := prepare_subsequence G H r
  exact ⟨j,hj,⟨p.W,fun n => ⟨(p.p n).input,(p.p n).output⟩⟩,
    fun A => assemble p A G (conditional N) H⟩

/-- Theorem 3. All matrices come from one subsequence and one common
    matricial ultraproduct, for every fixed finite side graph. -/
theorem robust_rows (h : Inputs) (r : Sequence S α β) :
    ∃ r' : Sequence S α β, ∃ A : Affiliated r'.X r'.Y r'.s, Nonempty (Rows A.dim S α β) := by
  obtain ⟨G,N,H,T⟩ := h
  obtain ⟨j,hj,hb,hr⟩ := robust_subsequence G N H r
  let r' := r.sub j hj
  obtain ⟨a⟩ := padded (normalized G T) r'.X r'.Y r'.s r'.pos r'.grow hb
  exact ⟨r',a,hr a⟩

#print axioms robust_subsequence

#print axioms robust_rows
end Network.Align