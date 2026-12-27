import Network.AlignAssembly
import Network.AlignGraph

noncomputable section
namespace Network.Align
open Filter Set
open scoped _root_.Topology
variable {V : Type} [Fintype V] {S : SideGraph V} {α : V → ℝ} {β : ℝ}

/-- Any closed constraint on the vector of widths, proved for all exact
    affiliated diagrams, also holds on the closed robust region. -/
theorem closed_constraint (h : Inputs) (S : SideGraph V) (C : Set ((V → ℝ) × ℝ))
    (hc : IsClosed C)
    (valid : ∀ (u : (V → ℝ) × ℝ) (X Y : Widths) (s : ℕ → ℝ)
      (A : Affiliated X Y s), Rows A.dim S u.1 u.2 → u ∈ C) :
    closure {u : (V → ℝ) × ℝ | Nonempty (Sequence S u.1 u.2)} ⊆ C := by
  apply closure_minimal _ hc
  rintro u ⟨r⟩
  obtain ⟨_,A,⟨F⟩⟩ := robust_rows h r
  exact valid u _ _ _ A F

theorem fano_vector (h : Inputs) (q : ℕ) {d β : ℝ} {α : FanoWords q → ℝ}
    (r : Sequence (fanoPower q) α β) (hd : ∀ v, d ≤ α v) :
    ((58:ℝ)/19)^q * d ≤ β := by
  obtain ⟨_,A,⟨F⟩⟩ := robust_rows h r
  obtain ⟨D⟩ := F.images (fanoPower_self q) hd
  exact (power_lower A.split q D).trans_eq F.wire_trace

theorem fano_uniform (h : Inputs) (q : ℕ) :
    closure (UniformLimits (fanoPower q)) ⊆ Ici (((58:ℝ)/19)^q) := by
  apply closure_minimal _ isClosed_Ici
  have : Nonempty (FanoWords q) := Fintype.card_pos_iff.mp (by
    rw [fanoWords_card]; positivity)
  intro b hb
  obtain ⟨r⟩ := equal_sequence hb
  exact mem_Ici.mpr (by simpa using fano_vector h q (d := 1) r fun _ => le_rfl)

/-- A fixed graph for each q. Only the robust clause uses external inputs. -/
theorem fano_separation (h : Inputs) (q : ℕ) :
    Fintype.card (FanoWords q) = 7^q ∧
    IsLeast (IndexBinaryRegion (fanoIndex q)) ((3:ℝ)^q) ∧
    IsLeast (closure (GraphVanishingLimits (fanoPower q))) ((3:ℝ)^q) ∧
    (∀ {d b : ℕ} (f : GraphLinearIndexCode (fanoPower q) d b), GraphLinearExact f →
      ((58:ℝ)/19)^q * d ≤ b) ∧
    (∀ b ∈ closure (UniformLimits (fanoPower q)), ((58:ℝ)/19)^q ≤ b) ∧
    (0 < q → (3:ℝ)^q < ((58:ℝ)/19)^q) := by
  exact ⟨fanoWords_card q,fanoPower_binary_least q,fanoPower_vanishing_least q,
    fun f hf => fanoPower_linear_width_lower q f hf,
    fun _ hb => fano_uniform h q hb,
    fun hq => pow_lt_pow_left₀ (by norm_num) (by norm_num) hq.ne'⟩

#print axioms robust_rows
#print axioms closed_constraint
#print axioms fano_vector
#print axioms fano_uniform
#print axioms fano_separation
end Network.Align