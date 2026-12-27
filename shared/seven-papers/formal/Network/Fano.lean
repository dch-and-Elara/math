import Network.DecoderOnly
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases

namespace Network

open Finset

abbrev SideGraph (V : Type*) := V → Finset V

/-- An ordinary single-broadcast index code, with the vertex type left as a
    product for lexicographic powers. -/
structure GraphIndexCode {V : Type*} (S : SideGraph V) (d b : ℕ) (A : Type*) where
  send : (V → Fin d → A) → Fin b → A
  receive : (i : V) → (Fin b → A) × ((j : S i) → Fin d → A) → Fin d → A

def GraphSuccess {V A : Type*} {S : SideGraph V} {d b : ℕ}
    (f : GraphIndexCode S d b A) (x : V → Fin d → A) : Prop :=
  ∀ i, f.receive i (f.send x, fun j => x j) = x i

structure AcyclicSelection {V : Type*} (S : SideGraph V) where
  selected : Finset V
  rank : V → ℕ
  depth : ℕ
  rank_lt : ∀ i ∈ selected, rank i < depth
  side_earlier : ∀ i ∈ selected, ∀ j ∈ selected, j ∈ S i → rank j < rank i

/-- A successful source word is identified by its broadcast and the source groups
    outside the acyclic set. This applies only to simultaneously successful words. -/
theorem acyclic_reconstruct {V A : Type*} {S : SideGraph V} {d b : ℕ}
    (T : AcyclicSelection S) (f : GraphIndexCode S d b A) {x y : V → Fin d → A}
    (hx : GraphSuccess f x) (hy : GraphSuccess f y) (hw : f.send x = f.send y)
    (houtside : ∀ v ∉ T.selected, x v = y v) : x = y := by
  classical
  funext v
  induction v using (measure T.rank).wf.induction with
  | h v ih =>
    by_cases hv : v ∈ T.selected
    · rw [← hx v, ← hy v, hw]
      congr 1
      apply Prod.ext
      · rfl
      · funext w
        by_cases hh : w.val ∈ T.selected
        · exact ih w (T.side_earlier v hv w hh w.property)
        · exact houtside w hh
    · exact houtside v hv

/-- A uniform counting converse, with the number of failing words retained. -/
theorem acyclic_success_count {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    {S : SideGraph V} {d b : ℕ} (T : AcyclicSelection S) (f : GraphIndexCode S d b A) :
    open Classical in
    (univ.filter (GraphSuccess f)).card ≤
      Fintype.card A ^ (b + d*(Fintype.card V - T.selected.card)) := by
  classical
  let W := univ.filter (GraphSuccess f)
  let Outside := {v : V // v ∉ T.selected}
  let g (x : W) : (Fin b → A) × (Outside → Fin d → A) :=
    (f.send x.val, fun v => x.val v)
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    exact acyclic_reconstruct T f (mem_filter.mp x.property).2 (mem_filter.mp y.property).2
      (congrArg Prod.fst h) (fun v hv => congrFun (congrArg Prod.snd h) ⟨v,hv⟩)
  have hcard := Fintype.card_le_of_injective g hg
  have hO : Fintype.card Outside = Fintype.card V - T.selected.card := by
    let e : Outside ≃ ↥(T.selectedᶜ) :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    rw [Fintype.card_congr e, Fintype.card_coe, card_compl]
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    hO, ← pow_mul, ← pow_add, W] using hcard

noncomputable def graphSuccessProbability {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    {S : SideGraph V} {d b : ℕ} (f : GraphIndexCode S d b A) : ℝ :=
  open Classical in
  ((univ.filter (GraphSuccess f)).card : ℝ) / Fintype.card (V → Fin d → A)

private theorem nat_ratio_le_half {a N : ℕ} (hN : 0 < N) (h : a * 2 ≤ N) :
    (a : ℝ) / (N : ℝ) ≤ 1 / 2 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h' : (a : ℝ) * 2 ≤ N := by exact_mod_cast h
  apply (div_le_iff₀ hN').mpr
  linarith only [h']

/-- At any width below the integral acyclic lower bound, a binary code loses at
    least half the uniform source words. -/
theorem binary_acyclic_half {V : Type*} [Fintype V] [DecidableEq V]
    {S : SideGraph V} {d b : ℕ} (T : AcyclicSelection S) (f : GraphIndexCode S d b (Fin 2))
    (hb : b < d*T.selected.card) : graphSuccessProbability f ≤ 1/2 := by
  classical
  have hc := acyclic_success_count T f
  simp only [Fintype.card_fin] at hc
  have hV := card_le_univ (s := T.selected)
  have he : b + d*(Fintype.card V - T.selected.card) + 1 ≤ d*Fintype.card V := by
    have hh := Nat.mul_sub_left_distrib d (Fintype.card V) T.selected.card
    have hle := Nat.mul_le_mul_left d hV
    omega
  unfold graphSuccessProbability
  apply nat_ratio_le_half Fintype.card_pos
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  calc
    _ ≤ 2 ^ (b + d*(Fintype.card V - T.selected.card)) * 2 := Nat.mul_le_mul_right 2 hc
    _ = 2 ^ (b + d*(Fintype.card V - T.selected.card) + 1) := (pow_succ ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) he

/-- The zero-based unknown *other* messages at each receiver of the graph in 607 §5.
    In one-based notation these are 235, 347, 456, 157, 267, 124, 136. -/
def fanoUnknown : Fin 7 → Finset (Fin 7) :=
  ![{1,2,4}, {2,3,6}, {3,4,5}, {0,4,6}, {1,5,6}, {0,1,3}, {0,2,5}]

def fanoSide (i : Fin 7) : Finset (Fin 7) := (insert i (fanoUnknown i))ᶜ

def fanoAcyclic : AcyclicSelection fanoSide where
  selected := {0,1,2}
  rank := Fin.val
  depth := 3
  rank_lt := by decide
  side_earlier := by decide

private def fanoColumn (i : Fin 7) : Fin 3 → ZMod 2 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![0,1,1], ![1,0,1], ![1,1,1]] i

private def fanoReceiver (i : Fin 7) : Fin 3 → ZMod 2 :=
  ![![1,0,0], ![1,1,0], ![1,1,1], ![0,1,1], ![1,0,1], ![0,0,1], ![0,1,0]] i

private def fanoDot (i j : Fin 7) : ZMod 2 :=
  ∑ k, fanoReceiver i k * fanoColumn j k

private theorem fanoDot_self : ∀ i, fanoDot i i = 1 := by decide

private theorem fanoDot_interference : ∀ i j, j ∈ fanoUnknown i → fanoDot i j = 0 := by decide

noncomputable def fanoBinary : GraphIndexCode fanoSide 1 3 (Fin 2) where
  send x k := (ZMod.finEquiv 2).symm (∑ i, fanoColumn i k * ZMod.finEquiv 2 (x i 0))
  receive i z _ := (ZMod.finEquiv 2).symm ((∑ k, fanoReceiver i k * ZMod.finEquiv 2 (z.1 k)) -
    ∑ j : fanoSide i, fanoDot i j * ZMod.finEquiv 2 (z.2 j 0))

theorem fanoBinary_exact (x : Fin 7 → Fin 1 → Fin 2) : GraphSuccess fanoBinary x := by
  intro i
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  apply (ZMod.finEquiv 2).injective
  simp only [fanoBinary, RingEquiv.apply_symm_apply]
  have hoved : (∑ k : Fin 3, fanoReceiver i k * ∑ j : Fin 7,
        fanoColumn j k * ZMod.finEquiv 2 (x j 0)) =
      ∑ j, fanoDot i j * ZMod.finEquiv 2 (x j 0) := by
    simp only [fanoDot, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hoved, sub_eq_iff_eq_add]
  let p (j : Fin 7) := fanoDot i j * ZMod.finEquiv 2 (x j 0)
  have hdis : Disjoint (insert i (fanoUnknown i)) (fanoSide i) := disjoint_compl_right
  have hu : insert i (fanoUnknown i) ∪ fanoSide i = univ := union_compl _
  have hmem : i ∉ fanoUnknown i := by fin_cases i <;> decide
  have hz : ∑ j ∈ fanoUnknown i, p j = 0 :=
    sum_eq_zero fun j hj => by simp [p, fanoDot_interference i j hj]
  change (∑ j : Fin 7, p j) = ZMod.finEquiv 2 (x i 0) + ∑ j : fanoSide i, p j
  rw [show (∑ j : Fin 7, p j) = ∑ j ∈ (insert i (fanoUnknown i) ∪ fanoSide i), p j by rw [hu],
    sum_union hdis, sum_insert hmem, hz, add_zero, sum_coe_sort]
  simp [p, fanoDot_self]

theorem fano_binary_width_lower {d b : ℕ} (f : GraphIndexCode fanoSide d b (Fin 2))
    (h : 1/2 < graphSuccessProbability f) : 3*d ≤ b := by
  apply le_of_not_gt
  intro hb
  have hh : b < d*fanoAcyclic.selected.card := by
    have hc : fanoAcyclic.selected.card = 3 := by decide
    rw [hc, mul_comm]
    exact hb
  exact (not_lt_of_ge (binary_acyclic_half fanoAcyclic f hh)) h

#print axioms Network.acyclic_success_count
#print axioms Network.binary_acyclic_half
#print axioms Network.fanoBinary_exact
#print axioms Network.fano_binary_width_lower

end Network
