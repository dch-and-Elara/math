import Common.Small
import Common.ReachCheck
import Mathlib.Data.BitVec

namespace Journal.Forests.Small

open LabelledGraph

private structure CycleMask where
  right : Bool
  mask : Nat
  edge : Fin 13

/-- Each mask is on the indicated row. Its distinguished edge has an
alternative path in the mask, as checked below. -/
private def cycles (i : Fin 20) : CycleMask :=
  (#[⟨false, 324, 2⟩, ⟨false, 521, 0⟩, ⟨false, 2562, 1⟩, ⟨true, 74, 1⟩,
     ⟨true, 1600, 6⟩, ⟨true, 896, 7⟩, ⟨false, 4288, 6⟩, ⟨true, 4612, 2⟩,
     ⟨false, 1159, 0⟩, ⟨false, 7432, 3⟩, ⟨false, 3212, 2⟩, ⟨false, 5379, 0⟩,
     ⟨true, 2065, 0⟩, ⟨false, 562, 1⟩, ⟨true, 1418, 1⟩, ⟨true, 165, 0⟩,
     ⟨true, 4385, 0⟩, ⟨true, 5134, 1⟩, ⟨false, 1212, 2⟩, ⟨false, 5432, 3⟩
   ] : Array CycleMask)[i.val]?.getD ⟨false, 0, 0⟩

private def row (c : CycleMask) := if c.right then H else G

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem cycle_checked : ∀ i : Fin 20,
    bit (cycles i).mask (cycles i).edge = true ∧
    ((row (cycles i)).ends (cycles i).edge).2 ∈
      ReachCheck.cut (row (cycles i)) (bit (cycles i).mask) (cycles i).edge := by decide

private theorem cycle_obstructs (i : Fin 20) :
    ¬ (row (cycles i)).Forest (fun e => bit (cycles i).mask e = true) := by
  intro h
  apply h (cycles i).edge (cycle_checked i).1
  exact (ReachCheck.reaches _ _ _ _ _ (cycle_checked i).2).map id (by
    rintro u v ⟨f, hf, he⟩
    have hh : bit (cycles i).mask f = true ∧ f ≠ (cycles i).edge := by simpa using hf
    exact ⟨f, hh, he⟩)

private def monochromatic (x : Nat) (c : CycleMask) : Bool :=
  let inter := x &&& c.mask
  inter == 0 || inter == c.mask

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem exhaustive_chunks : ∀ (hi : Fin 64) (lo : Fin 128),
    (List.finRange 20).any (fun i => monochromatic (128 * hi.val + lo.val) (cycles i)) = true := by
  decide

private theorem exhaustive (x : Fin 8192) : ∃ i : Fin 20, monochromatic x.val (cycles i) = true := by
  let hi : Fin 64 := ⟨x.val / 128, by omega⟩
  let lo : Fin 128 := ⟨x.val % 128, by omega⟩
  have he : 128 * hi.val + lo.val = x.val := by dsimp [hi, lo]; omega
  obtain ⟨i, _, hh⟩ := List.any_eq_true.mp (he ▸ exhaustive_chunks hi lo)
  exact ⟨i, hh⟩

private def encode (col : Fin 13 → Fin 2) : BitVec 13 :=
  (BitVec.ofBoolListLE (List.ofFn (fun e => decide (col e = 1)))).cast (by simp)

private theorem encode_bit (col : Fin 13 → Fin 2) (e : Fin 13) :
    (encode col).toNat.testBit e.val = decide (col e = 1) := by
  change (encode col).getLsbD e.val = _
  rw [encode, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  simp only [Option.getD_some, List.getElem_ofFn]

theorem rows_not_two : ¬ G.Colouring H 2 := by
  rintro ⟨col, hc⟩
  let x : Fin 8192 := (encode col).toFin
  obtain ⟨i, hi⟩ := exhaustive x
  change ((x.val &&& (cycles i).mask) == 0 ||
    (x.val &&& (cycles i).mask) == (cycles i).mask) = true at hi
  have noMono (j : Fin 2) (hj : ∀ e, bit (cycles i).mask e = true → col e = j) : False := by
    apply cycle_obstructs i
    apply forest_mono (s := fun e => bit (cycles i).mask e = true) ?_ hj
    unfold row
    split
    · exact (hc j).2
    · exact (hc j).1
  simp only [Bool.or_eq_true, beq_iff_eq] at hi
  rcases hi with hi | hi
  · apply noMono 0
    intro e he
    have hh := congrArg (fun m : Nat => m.testBit e.val) hi
    change (cycles i).mask.testBit e.val = true at he
    simp only [Nat.testBit_and, he, Bool.and_true, Nat.zero_testBit] at hh
    change (encode col).toNat.testBit e.val = false at hh
    rw [encode_bit, decide_eq_false_iff_not] at hh
    omega
  · apply noMono 1
    intro e he
    have hh := congrArg (fun m : Nat => m.testBit e.val) hi
    change (cycles i).mask.testBit e.val = true at he
    simp only [Nat.testBit_and, he, Bool.and_true] at hh
    change (encode col).toNat.testBit e.val = true at hh
    rwa [encode_bit, decide_eq_true_eq] at hh

#print axioms rows_not_two

end Journal.Forests.Small
