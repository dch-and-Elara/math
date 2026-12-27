import Network.DecoderOnly
import Network.FanoLinear

namespace Network

variable {s d r b : ℕ} {S : SideInfo s} {A : Type}

/-- A fixed chart mask supplies its own packer and unpacker on each group.
    Both are evaluated on the demanded group or on an authorized raw side. -/
structure FormatMaskCharts (A : Type) (s d r : ℕ) where
  pack : (i : Fin s) → (Fin d → A) → Block r
  unpack : (i : Fin s) → Block r → Fin d → A

/-- Pack type metadata into one real coordinate. No gain bound is attached
    to the metadata test. The remaining coordinates carry the exact linear
    broadcast on padded intrinsic blocks. -/
noncomputable def formatMetadataCode {M : Type*} [Encodable M] [Nonempty M]
    (tag : (Fin s → Fin d → A) → M)
    (chart : M → FormatMaskCharts A s d r)
    (lin : GraphLinearIndexCode S r b) : IndexCode S d (1+b) A ℝ := by
  let e (m : M) : ℝ := Encodable.encode m
  let read : ℝ → M := Function.invFun e
  exact ⟨fun x => Fin.addCases (fun _ => e (tag x))
    (lin.send fun i => (chart (tag x)).pack i (x i)), fun i z =>
      let c := chart (read (z.1 (Fin.castAdd b 0)))
      c.unpack i (lin.receive i
        (fun k => z.1 (Fin.natAdd 1 k), fun j => c.pack j (z.2 j)))⟩

theorem format_metadata_execution {M : Type*} [Encodable M] [Nonempty M]
    (tag : (Fin s → Fin d → A) → M)
    (chart : M → FormatMaskCharts A s d r)
    (lin : GraphLinearIndexCode S r b) (hlin : GraphLinearExact lin)
    (x : Fin s → Fin d → A) :
    let f := formatMetadataCode tag chart lin
    ∀ i, f.decode i (f.send x, fun j => x j) =
      (chart (tag x)).unpack i ((chart (tag x)).pack i (x i)) := by
  intro f i
  let e (m : M) : ℝ := Encodable.encode m
  have he : Function.Injective e := by
    intro x y h
    apply Encodable.encode_injective
    change (Encodable.encode x : ℝ) = (Encodable.encode y : ℝ) at h
    exact_mod_cast h
  let X : Fin s → Block r := fun j => (chart (tag x)).pack j (x j)
  have hh : Function.invFun e (f.send x (Fin.castAdd b 0)) = tag x := by
    have hsent : f.send x (Fin.castAdd b 0) = e (tag x) := by
      simp [f, formatMetadataCode, e]
    rw [hsent]
    exact Function.leftInverse_invFun he _
  have hwire (k : Fin b) : f.send x (Fin.natAdd 1 k) = lin.send X k := by
    simp [f, formatMetadataCode, X]
  change (chart (Function.invFun e (f.send x (Fin.castAdd b 0)))).unpack i
    (lin.receive i (fun k => f.send x (Fin.natAdd 1 k), fun j =>
      (chart (Function.invFun e (f.send x (Fin.castAdd b 0)))).pack j (x j))) = _
  simp only [hh, hwire]
  exact congrArg ((chart (tag x)).unpack i) (hlin X i)

theorem format_metadata_exact_on {M : Type*} [Encodable M] [Nonempty M]
    (tag : (Fin s → Fin d → A) → M)
    (chart : M → FormatMaskCharts A s d r)
    (lin : GraphLinearIndexCode S r b) (hlin : GraphLinearExact lin)
    (K : Set (Fin s → Fin d → A))
    (hchart : ∀ x ∈ K, ∀ i, (chart (tag x)).unpack i ((chart (tag x)).pack i (x i)) = x i) :
    ∀ x ∈ K, ∀ i,
      let f := formatMetadataCode tag chart lin
      f.decode i (f.send x, fun j => x j) = x i := by
  intro x hx i
  exact (format_metadata_execution tag chart lin hlin x i).trans (hchart x hx i)

#print axioms Network.format_metadata_execution
#print axioms Network.format_metadata_exact_on

end Network
