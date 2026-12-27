import Network.Fano

namespace Network

open Finset Filter
open scoped _root_.Topology

variable {V W A : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def lexSide (S : SideGraph V) (T : SideGraph W) : SideGraph (V × W) :=
  fun i => univ.filter fun j => j.1 ∈ S i.1 ∨ (j.1 = i.1 ∧ j.2 ∈ T i.2)

@[simp] theorem mem_lexSide {S : SideGraph V} {T : SideGraph W} {i j : V × W} :
    j ∈ lexSide S T i ↔ j.1 ∈ S i.1 ∨ (j.1 = i.1 ∧ j.2 ∈ T i.2) := by
  simp only [lexSide, mem_filter, mem_univ, true_and]

def lexAcyclic {S : SideGraph V} {T : SideGraph W}
    (C : AcyclicSelection S) (D : AcyclicSelection T) : AcyclicSelection (lexSide S T) where
  selected := C.selected.product D.selected
  rank i := C.rank i.1 * D.depth + D.rank i.2
  depth := C.depth * D.depth
  rank_lt := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
    calc
      _ < C.rank i.1 * D.depth + D.depth := Nat.add_lt_add_left (D.rank_lt _ hi₂) _
      _ = (C.rank i.1 + 1) * D.depth := by rw [Nat.add_mul, one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (C.rank_lt _ hi₁)
  side_earlier := by
    intro i hi j hj hjSide
    obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
    obtain ⟨hj₁,hj₂⟩ := mem_product.mp hj
    rcases mem_lexSide.mp hjSide with hx | ⟨he,hx⟩
    · calc
        _ < C.rank j.1 * D.depth + D.depth := Nat.add_lt_add_left (D.rank_lt _ hj₂) _
        _ = (C.rank j.1 + 1) * D.depth := by rw [Nat.add_mul, one_mul]
        _ ≤ C.rank i.1 * D.depth := Nat.mul_le_mul_right _ (C.side_earlier _ hi₁ _ hj₁ hx)
        _ ≤ _ := Nat.le_add_right _ _
    · rw [he]
      exact Nat.add_lt_add_left (D.side_earlier _ hi₂ _ hj₂ hx) _

@[simp] theorem lexAcyclic_card {S : SideGraph V} {T : SideGraph W}
    (C : AcyclicSelection S) (D : AcyclicSelection T) :
    (lexAcyclic C D).selected.card = C.selected.card * D.selected.card := card_product _ _

/-- Encode each inner cluster, and apply the one-symbol outer code to every
    coordinate of the resulting inner broadcast. -/
def lexIndexCode {S : SideGraph V} {T : SideGraph W} {d c b : ℕ}
    (outer : GraphIndexCode S 1 b A) (inner : GraphIndexCode T d c A) :
    GraphIndexCode (lexSide S T) d (c*b) A where
  send x q :=
    let (l,k) := finProdFinEquiv.symm q
    outer.send (fun v _ => inner.send (fun w => x (v,w)) l) k
  receive i z :=
    let toInner (l : Fin c) :=
      outer.receive i.1
        (fun k => z.1 (finProdFinEquiv (l,k)), fun j _ =>
          inner.send (fun w => z.2 ⟨(j,w), mem_lexSide.mpr (Or.inl j.property)⟩) l) 0
    inner.receive i.2 (toInner, fun w =>
      z.2 ⟨(i.1,w), mem_lexSide.mpr (Or.inr ⟨rfl,w.property⟩)⟩)

theorem lexIndexCode_exact {S : SideGraph V} {T : SideGraph W} {d c b : ℕ}
    (outer : GraphIndexCode S 1 b A) (inner : GraphIndexCode T d c A)
    (ho : ∀ x, GraphSuccess outer x) (hi : ∀ x, GraphSuccess inner x) (x : V × W → Fin d → A) :
    GraphSuccess (lexIndexCode outer inner) x := by
  intro i
  have hout (l : Fin c) :
      outer.receive i.1
        ((fun k => (lexIndexCode outer inner).send x (finProdFinEquiv (l,k))),
          fun j _ => inner.send (fun w => x (j,w)) l) 0 =
        inner.send (fun w => x (i.1,w)) l := by
    simpa only [lexIndexCode, Equiv.symm_apply_apply] using
      congrFun (ho (fun v (_ : Fin 1) => inner.send (fun w => x (v,w)) l) i.1) 0
  have hin : inner.receive i.2 (inner.send (fun w => x (i.1,w)), fun j => x (i.1,j)) = x i :=
    hi (fun w => x (i.1,w)) i.2
  rw [← hin]
  change inner.receive i.2 _ = _
  congr 1
  apply Prod.ext
  · funext l
    exact hout l
  · rfl

def FanoWords : ℕ → Type
  | 0 => Unit
  | q+1 => Fin 7 × FanoWords q

instance fanoWordsFintype (q : ℕ) : Fintype (FanoWords q) :=
  match q with
  | 0 => inferInstanceAs (Fintype Unit)
  | q+1 =>
    letI := fanoWordsFintype q
    inferInstanceAs (Fintype (Fin 7 × FanoWords q))

instance fanoWordsDecidableEq (q : ℕ) : DecidableEq (FanoWords q) :=
  match q with
  | 0 => inferInstanceAs (DecidableEq Unit)
  | q+1 =>
    letI := fanoWordsDecidableEq q
    inferInstanceAs (DecidableEq (Fin 7 × FanoWords q))

def fanoPower : (q : ℕ) → SideGraph (FanoWords q)
  | 0 => fun _ => ∅
  | q+1 => lexSide fanoSide (fanoPower q)

theorem fanoWords_card (q : ℕ) : Fintype.card (FanoWords q) = 7^q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change Fintype.card (Fin 7 × FanoWords q) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ, mul_comm]

def fanoPowerAcyclic : (q : ℕ) → AcyclicSelection (fanoPower q)
  | 0 => ⟨{()}, fun _ => 0, 1, fun _ _ => by decide, fun _ _ _ _ h => by simp [fanoPower] at h⟩
  | q+1 => lexAcyclic fanoAcyclic (fanoPowerAcyclic q)

theorem fanoPowerAcyclic_card (q : ℕ) : (fanoPowerAcyclic q).selected.card = 3^q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (lexAcyclic fanoAcyclic (fanoPowerAcyclic q)).selected.card = 3^(q+1)
    rw [lexAcyclic_card, ih, show fanoAcyclic.selected.card = 3 by decide, pow_succ, mul_comm]

noncomputable def fanoPowerBinary : (q : ℕ) → GraphIndexCode (fanoPower q) 1 (3^q) (Fin 2)
  | 0 => ⟨fun x => x (), fun _ z => z.1⟩
  | q+1 => lexIndexCode fanoBinary (fanoPowerBinary q)

theorem fanoPowerBinary_exact (q : ℕ) : ∀ x, GraphSuccess (fanoPowerBinary q) x := by
  induction q with
  | zero => rintro x ⟨⟩; rfl
  | succ q ih =>
    exact lexIndexCode_exact fanoBinary (fanoPowerBinary q) fanoBinary_exact ih

theorem fanoPower_binary_width_lower (q : ℕ) {d b : ℕ}
    (f : GraphIndexCode (fanoPower q) d b (Fin 2)) (h : 1/2 < graphSuccessProbability f) :
    3^q*d ≤ b := by
  apply le_of_not_gt
  intro hb
  have hb' : b < d*(fanoPowerAcyclic q).selected.card := by
    rwa [fanoPowerAcyclic_card, mul_comm]
  exact (not_lt_of_ge (binary_acyclic_half (fanoPowerAcyclic q) f hb')) h

/-- For uniform binary blocks on the actual lexicographic graph, even vanishing
    block error cannot improve the rate below `3^q`. -/
theorem fanoPower_vanishing_rate_lower (q : ℕ) (d b : ℕ → ℕ) (hd : ∀ j, 0 < d j)
    (f : ∀ j, GraphIndexCode (fanoPower q) (d j) (b j) (Fin 2))
    (hgood : Tendsto (fun j => graphSuccessProbability (f j)) atTop (𝓝 1))
    {r : ℝ} (hr : Tendsto (fun j => (b j : ℝ)/d j) atTop (𝓝 r)) : (3 : ℝ)^q ≤ r := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hr
  filter_upwards [hgood.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1))] with j hj
  exact (le_div_iff₀ (by exact_mod_cast hd j)).mpr
    (by exact_mod_cast fanoPower_binary_width_lower q (f j) hj)

#print axioms Network.fanoPowerBinary_exact
#print axioms Network.fanoPower_vanishing_rate_lower

end Network
