import Blocks.Counting

namespace Journal.Blocks

abbrev BlockColouring (k t : Nat) := Fin t → Label k → Fin k

def graphCost {k t : Nat} (colour : BlockColouring k t) (b : Fin t) : Nat :=
  sumFin fun c => gNullity (colourCounts (colour b) c)

def matchingCost {k t : Nat} (colour : BlockColouring k t) (b : Fin t) : Nat :=
  sumFin fun c => hNullity (colourCounts (colour b) c)

def damaged {k t : Nat} (colour : BlockColouring k t) (b : Fin t) : Nat :=
  if 0 < graphCost colour b then 1 else 0

def undamaged {k t : Nat} (colour : BlockColouring k t) (b : Fin t) : Nat :=
  if graphCost colour b = 0 then 1 else 0

def damagedCount {k t : Nat} (colour : BlockColouring k t) : Nat :=
  sumFin (damaged colour)

def undamagedCount {k t : Nat} (colour : BlockColouring k t) : Nat :=
  sumFin (undamaged colour)

theorem damagedCount_add_undamagedCount {k t : Nat} (colour : BlockColouring k t) :
    damagedCount colour + undamagedCount colour = t := by
  unfold damagedCount undamagedCount
  rw [← sumFin_add]
  refine (sumFin_congr ?_).trans ((sumFin_const t 1).trans (Nat.mul_one t))
  intro b
  unfold damaged undamaged
  split <;> split <;> omega

theorem damagedCount_le {k t a : Nat} (colour : BlockColouring k t)
    (hg : ∀ c, (sumFin fun b => gNullity (colourCounts (colour b) c)) ≤ a) :
    damagedCount colour ≤ k * a := by
  unfold damagedCount
  calc
    sumFin (damaged colour) ≤ sumFin (graphCost colour) := by
      apply sumFin_le
      intro b
      unfold damaged
      split <;> omega
    _ = sumFin (fun c => sumFin fun b => gNullity (colourCounts (colour b) c)) :=
      sumFin_swap _
    _ ≤ sumFin (fun _ : Fin k => a) := sumFin_le hg
    _ = k * a := sumFin_const k a

theorem twice_undamagedCount_le {k t b : Nat} (hk : 2 ≤ k) (colour : BlockColouring k t)
    (hh : ∀ c, (sumFin fun i => hNullity (colourCounts (colour i) c)) ≤ b) :
    2 * undamagedCount colour ≤ k * b := by
  unfold undamagedCount
  have he : 2 * sumFin (undamaged colour) =
      sumFin (fun i => undamaged colour i + undamaged colour i) := by
    rw [sumFin_add, Nat.two_mul]
  rw [he]
  calc
    _ ≤ sumFin (matchingCost colour) := by
      apply sumFin_le
      intro i
      by_cases hz : graphCost colour i = 0
      · have hg (c : Fin k) : gNullity (colourCounts (colour i) c) = 0 := by
          by_cases h : gNullity (colourCounts (colour i) c) = 0
          · exact h
          · have hp := sumFin_pos_of_pos (fun j => gNullity (colourCounts (colour i) j))
              c (Nat.pos_of_ne_zero h)
            exact (Nat.ne_of_gt hp hz).elim
        simpa [undamaged, hz, matchingCost] using undamaged_costs_two hk (colour i) hg
      · simp [undamaged, hz]
    _ = sumFin (fun c => sumFin fun i => hNullity (colourCounts (colour i) c)) :=
      sumFin_swap _
    _ ≤ sumFin (fun _ : Fin k => b) := sumFin_le hh
    _ = k * b := sumFin_const k b

/-- Budgets are per colour across all blocks, with no bound imposed on individual blocks. -/
theorem block_bound {k t a b : Nat} (hk : 2 ≤ k) (colour : BlockColouring k t)
    (hg : ∀ c, (sumFin fun i => gNullity (colourCounts (colour i) c)) ≤ a)
    (hh : ∀ c, (sumFin fun i => hNullity (colourCounts (colour i) c)) ≤ b) :
    t ≤ k * a + (k * b) / 2 := by
  have hp := damagedCount_add_undamagedCount colour
  have hd := damagedCount_le colour hg
  have hu := twice_undamagedCount_le hk colour hh
  omega

theorem no_colouring_with_root_budgets {k t : Nat} (hk : 2 ≤ k)
    (ht : 3 * k * (k - 1) / 2 < t) (colour : BlockColouring k t)
    (hg : ∀ c, (sumFin fun i => gNullity (colourCounts (colour i) c)) ≤ k - 1)
    (hh : ∀ c, (sumFin fun i => hNullity (colourCounts (colour i) c)) ≤ k - 1) :
    False := by
  have h := block_bound hk colour hg hh
  rw [Nat.mul_assoc] at ht
  omega

#print axioms Journal.Blocks.damagedCount_le
#print axioms Journal.Blocks.twice_undamagedCount_le
#print axioms Journal.Blocks.block_bound
#print axioms Journal.Blocks.no_colouring_with_root_budgets

end Journal.Blocks
