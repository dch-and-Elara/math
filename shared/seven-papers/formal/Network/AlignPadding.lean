import Network.AlignRing

noncomputable section
namespace Network.Align
open Filter
open scoped _root_.Topology

/-- Only the ordinary *normalized* tracial ultraproduct in actual positive
    integer dimensions is required. Both corners may be zero. -/
def NormalizedMatrices : Prop := ∀ (X Y : Widths) (m : ℕ → ℕ),
    (∀ n, 0 < m n) → (∀ n, Fintype.card (X.atN n) + Fintype.card (Y.atN n) ≤ m n) →
    Nonempty (Affiliated X Y (fun n => m n))

def Dimension.scale {K E : Type} [Ring K] [AddCommGroup E] [Module K E]
    (D : Dimension K E) (c : ℝ) (h : 0 < c) : Dimension K E where
  dim X := c * D.dim X
  bot := by rw [D.bot,mul_zero]
  modular X Y := by rw [← mul_add,D.modular,mul_add]
  embed X Y f hf := mul_le_mul_of_nonneg_left (D.embed X Y f hf) h.le
  prod X Y Z T f hf := by
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (D.prod X Y Z T f hf) h.le
  noTwo := D.noTwo

theorem padding (X Y : Widths) (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (hg : Tendsto s atTop atTop)
    (C : ℝ) (hb : ∀ n, size (X.atN n) ≤ C*s n ∧ size (Y.atN n) ≤ C*s n) :
    ∃ (m : ℕ → ℕ) (c : ℝ), 0 < c ∧
      (∀ n, Fintype.card (X.atN n) + Fintype.card (Y.atN n) + ⌈s n⌉₊ ≤ m n) ∧
      Tendsto (fun n => (m n : ℝ)/s n) atTop (𝓝 c) := by
  let L := ⌈2*C⌉₊
  refine ⟨fun n => (L+1)*⌈s n⌉₊, (L:ℝ)+1, by positivity,fun n => ?_,?_⟩
  · change _ ≤ (L+1)*⌈s n⌉₊
    rw [add_mul,one_mul]
    apply Nat.add_le_add_right
    have hh : size (X.atN n) + size (Y.atN n) ≤ (L:ℝ)*⌈s n⌉₊ := by
      have h1 := mul_le_mul_of_nonneg_right (show 2*C ≤ (L:ℝ) from Nat.le_ceil _) (hs n).le
      have h2 := mul_le_mul_of_nonneg_left (Nat.le_ceil (s n)) (Nat.cast_nonneg (α := ℝ) L)
      linarith only [(hb n).1,(hb n).2,h1,h2]
    unfold size at hh
    exact_mod_cast hh
  · have h := (tendsto_nat_ceil_div_atTop.comp hg).const_mul ((L:ℝ)+1)
    simpa [Function.comp_def, mul_div_assoc] using h

variable {s t : ℕ → ℝ} {c : ℝ}
private theorem rebase {l : Filter ℕ} {f : ℕ → ℝ} {a : ℝ}
    (hs : ∀ n, 0 < s n) (hc : 0 < c) (ht : Tendsto (fun n => t n/s n) l (𝓝 c))
    (h : Tendsto (fun n => f n/s n) l (𝓝 a)) :
    Tendsto (fun n => f n/t n) l (𝓝 (a/c)) := by
  apply (h.div ht hc.ne').congr
  intro n
  exact div_div_div_cancel_right₀ (hs n).ne' _ _

theorem reweight {X Y : Widths} (A : Affiliated X Y t)
    (hs : ∀ n, 0 < s n) (hst : ∀ n, s n ≤ t n)
    (hc : 0 < c) (ht : Tendsto (fun n => t n/s n) atTop (𝓝 c)) :
    Nonempty (Affiliated X Y s) := by
  refine ⟨{ A with
    dim := A.dim.scale c hc
    kernel := ?_
    measure := ?_
    trace := ?_ }⟩
  · intro i j f hf
    rw [A.kernel i j f hf]
    have hu := ht.mono_left A.free
    constructor
    · intro h
      have h' := h.mul hu
      rw [zero_mul] at h'
      apply h'.congr
      intro n
      exact div_mul_div_cancel₀ (lt_of_lt_of_le (hs n) (hst n)).ne'
    · intro h
      simpa only [zero_div] using rebase hs hc hu h
  · intro O ho
    obtain ⟨δ,hδ,h⟩ := A.measure O ho
    refine ⟨δ,hδ,fun i j f hf hsmall => h i j f hf ?_⟩
    filter_upwards [hsmall] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_left (hst n) hδ.le)
  · intro i p r h
    change c * A.dim.dim (ideal (A.rep i i (fun n => mask (p n)))) = r
    rw [A.trace i p _ (rebase hs hc ht h),mul_div_cancel₀ _ hc.ne']

theorem padded (M : NormalizedMatrices) : Matricial := by
  rintro X Y s hs hg ⟨C,hb⟩
  obtain ⟨m,c,hc,hm,ht⟩ := padding X Y s hs hg C hb
  have hle (n) : s n ≤ (m n:ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.le_add_left _ _).trans (hm n))
  obtain ⟨A⟩ := M X Y m (fun n => by exact_mod_cast (hs n).trans_le (hle n))
    (fun n => (Nat.le_add_right _ _).trans (hm n))
  exact reweight A hs hle hc ht

#print axioms padding
#print axioms padded
end Network.Align