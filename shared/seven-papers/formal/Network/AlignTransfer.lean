import Network.AlignRing
noncomputable section
namespace Network.Align
open Filter
open scoped _root_.Topology Classical
variable {V : Type} {S : SideGraph V} {α : V → ℝ} {β : ℝ}
  {r : Sequence S α β} (d : Prepared r) (A : Affiliated r.X r.Y r.s)

def Prepared.broadcast : Rect r.X r.Y := fun n => (d.f n).F
def diag (r : Sequence S α β) (v : V) : Rect r.X r.X := fun n => own (r.g n) v
def miss (r : Sequence S α β) (v : V) : Rect r.X r.X := fun n => unknown S (r.g n) v
theorem diag_bd (v : V) : Bdd (diag r v) := ⟨1,fun _ => mask_bound _⟩
theorem miss_bd (v : V) : Bdd (miss r v) := ⟨1,fun _ => mask_bound _⟩
theorem Prepared.bd (d : Prepared r) : Bdd d.broadcast := ⟨1,fun n => (d.f n).op⟩
theorem orth_bd {I : Type} [Fintype I] {P : Mat I I} (h : Orth P) : Bound P 1 := by
  intro z
  rw [one_pow,one_mul]
  have he := h.2 (P z) z
  rw [h.1 z] at he
  have hsum : 2 * ∑ i, P z i * z i ≤ sq (P z) + sq z := by
    unfold sq
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (P z i - z i)]
  rw [he] at hsum
  simp only [← pow_two] at hsum
  unfold sq at *
  linarith

set_option maxHeartbeats 500000 in
theorem approximate (G : Chaos) (M : NormalMGF) (H : SVD) (v : V)
    (O : Set A.R) (ho : O ∈ 𝓝 (0 : A.R)) :
    ∃ y : A.R, A.rep false false (diag r v) * A.rep false false (miss r v) -
      y * (A.rep false true d.broadcast * A.rep false false (miss r v)) ∈ O := by
  obtain ⟨δ,hδ,hclose⟩ := A.measure O ho
  obtain ⟨a,C,L,η,τ,ha,hη,hτ,⟨f,hf⟩,hl⟩ := vanishing G d.W r.K hδ d.limit
  choose T P hp hu ht hb he using fun n => cut H (d.p n) (d.f n) v hτ
  have hT : Bdd (X := r.Y) (Y := r.X) T := ⟨τ⁻¹,ht⟩
  have hP : Bdd (X := r.X) (Y := r.X) P := ⟨1,fun n => orth_bd (hp n)⟩
  have hD := diag_bd (r := r) v
  have hU := miss_bd (r := r) v
  have herr : A.rep false false (Rect.mul (diag r v) P) ∈ O := by
    apply hclose false false _ (hD.mul hP)
    apply A.free
    filter_upwards [hl] with n hn
    exact (alignment G M (d.p n) r.nonneg (r.gain n) hf hη ha v (P n) (hp n) (hu n)
      (hb n)).trans (mul_le_mul_of_nonneg_right hn.le (r.pos n).le)
  have ht' := A.mul false true false T (Rect.mul d.broadcast (miss r v)) hT (d.bd.mul hU)
  have hcut : Rect.mul T (Rect.mul d.broadcast (miss r v)) = miss r v - P := funext he
  erw [hcut, A.sub false false _ _ hU hP, A.mul false false true _ _ d.bd hU] at ht'
  erw [A.mul false false false _ _ hD hP] at herr
  refine ⟨A.rep false false (diag r v) * A.rep true false T,?_⟩
  rw [mul_assoc,← ht',← mul_sub,sub_sub_cancel]
  exact herr

theorem transfer (G : Chaos) (M : NormalMGF) (H : SVD) (v : V) :
    ∃ y : A.R, A.rep false false (diag r v) * A.rep false false (miss r v) =
      y * (A.rep false true d.broadcast * A.rep false false (miss r v)) :=
  exact_factor A.reg _ _ (approximate d A G M H v)

#print axioms transfer
end Network.Align