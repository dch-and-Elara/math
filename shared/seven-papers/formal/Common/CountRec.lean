import Common.CutCount

namespace Journal.Forests.Small.Count
open LabelledGraph Finset

def partialSet (n : ℕ) (x : Col) (b : Bool) (e : Fin 13) : Prop :=
  n ≤ e.val ∧ x e = b

def Good (R : Row) (n : ℕ) (x : Col) : Prop := ∀ b, R.Forest (partialSet n x b)

def Compatible (n : ℕ) (x y : Col) : Prop :=
  ∀ e, n ≤ e.val → y e = x e

noncomputable def finish (R : Row) (n : ℕ) (x : Col) : Finset Col := by
  classical
  exact univ.filter fun y => Good R 0 y ∧ Compatible n x y

lemma mem_finish (R : Row) (n : ℕ) (x y : Col) :
    y ∈ finish R n x ↔ Good R 0 y ∧ Compatible n x y := by
  simp [finish]

lemma divide (R : Row) (n : ℕ) (x : Col) (hn : n < 13) :
    (finish R (n+1) x).card =
      (finish R n (Function.update x ⟨n,hn⟩ true)).card +
      (finish R n (Function.update x ⟨n,hn⟩ false)).card := by
  let e : Fin 13 := ⟨n,hn⟩
  have hh (b : Bool) : finish R n (Function.update x e b) =
      (finish R (n+1) x).filter (fun y => y e = b) := by
    ext y
    rw [mem_filter,mem_finish,mem_finish]
    constructor
    · rintro ⟨h,hc⟩
      refine ⟨⟨h,fun f hf => ?_⟩,by simpa using hc e le_rfl⟩
      have hne : f ≠ e := by intro a; subst f; simp [e] at hf
      simpa [hne] using hc f (by omega)
    · rintro ⟨⟨h,hc⟩,he⟩
      refine ⟨h,fun f hf => ?_⟩
      by_cases he' : f=e
      · subst f; simpa
      · have hne : f.val ≠ n := fun e' => he' (Fin.ext e')
        rw [Function.update_of_ne he',hc f (by omega)]
  change _ = (finish R n (Function.update x e true)).card +
    (finish R n (Function.update x e false)).card
  rw [hh,hh]
  simpa using (card_filter_add_card_filter_not (s:=finish R (n+1) x) (fun y => y e = true)).symm

lemma update_set (n : ℕ) (hn : n < 13) (x : Col) (b c : Bool) :
    partialSet n (Function.update x ⟨n,hn⟩ b) c =
      (fun f => (f = ⟨n,hn⟩ ∧ c = b) ∨ partialSet (n+1) x c f) := by
  funext f
  by_cases e : f = ⟨n,hn⟩
  · subst f; simp [partialSet,eq_comm]
  · have hne : f.val ≠ n := fun h => e (Fin.ext h)
    rw [show partialSet n (Function.update x ⟨n,hn⟩ b) c f =
      (n ≤ f.val ∧ Function.update x ⟨n,hn⟩ b f = c) from rfl,Function.update_of_ne e]
    simp [e,partialSet,show n ≤ f.val ↔ n+1 ≤ f.val by omega]

def search (t : ℕ → ℕ) : ℕ → (Bool → ℕ) → ℕ
  | 0,_ => 1
  | n+1,m =>
    let branch (b : Bool) :=
      let v := m b &&& t n
      if v = m b then 0 else search t n (fun c => if c = b then v else m c)
    branch true + branch false

lemma good_finish {R : Row} {n : ℕ} {x : Col} (h : (finish R n x).Nonempty) : Good R n x := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨hg,hc⟩ := (mem_finish _ _ _ _).mp hy
  intro b
  exact forest_mono (hg b) (fun e he => ⟨Nat.zero_le _,(hc e he.1).trans he.2⟩)

theorem correct (R : Row) (t : ℕ → ℕ) (ht : Table R t)
    (n : ℕ) (hn : n ≤ 13) (m : Bool → ℕ) (x : Col)
    (hx : Good R n x) (hm : ∀ b, Valid R (partialSet n x b) (m b)) :
    search t n m = (finish R n x).card := by
  induction n generalizing m x with
  | zero =>
    have he : finish R 0 x = {x} := by
      ext y
      rw [mem_finish,mem_singleton]
      exact ⟨fun h => funext fun e => h.2 e (Nat.zero_le _),by rintro rfl; exact ⟨hx,fun _ _ => rfl⟩⟩
    rw [he,card_singleton,search]
  | succ n ih =>
    rw [divide R n x hn,search]
    have branch (b : Bool) :
        (if m b &&& t n = m b then 0 else
          search t n (fun c => if c = b then (m b &&& t n) else m c)) =
        (finish R n (Function.update x ⟨n,hn⟩ b)).card := by
      have eq : partialSet n (Function.update x ⟨n,hn⟩ b) b =
          (fun f => f=⟨n,hn⟩ ∨ partialSet (n+1) x b f) := by rw [update_set]; simp
      have ne (c : Bool) (h : c ≠ b) : partialSet n (Function.update x ⟨n,hn⟩ b) c =
          partialSet (n+1) x c := by rw [update_set]; simp [h]
      have test : R.Forest (partialSet n (Function.update x ⟨n,hn⟩ b) b) ↔ (m b &&& t n) ≠ m b := by
        rw [eq,add_edge R _ _ (by simp [partialSet]) (hx b)]
        exact (can_add (hm b) ht ⟨n,hn⟩).symm
      split
      next h =>
        symm
        by_contra he
        exact test.mp (good_finish (card_pos.mp (Nat.pos_of_ne_zero he)) b) h
      next h =>
        apply ih (by omega)
        · intro c
          by_cases hc : c=b
          · subst c; exact test.mpr h
          · rw [ne _ hc]; exact hx _
        · intro c
          by_cases hc : c=b
          · subst c; rw [eq,ite_eq_left rfl]; exact valid_next (hm _) ht ⟨n,hn⟩
          · rw [ne _ hc,ite_eq_right hc]; exact hm _
    exact congrArg₂ (· + ·) (branch true) (branch false)

def partitions (R : Row) := {y : Col // ∀ b, R.Forest (fun e => y e = b)}

theorem total (R : Row) (t : ℕ → ℕ) (ht : Table R t) :
    Nat.card (partitions R) = search t 13 (fun _ => 2^256-1) := by
  classical
  let x : Col := fun _ => false
  have empty (b : Bool) (e : Fin 13) : ¬ partialSet 13 x b e := fun h => (not_le.mpr e.isLt) h.1
  have g : Good R 13 x := fun b e h => (empty b e h).elim
  have v (b : Bool) : Valid R (partialSet 13 x b) (2^256-1) := by
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    simp [Fits,empty]
  rw [correct R t ht 13 le_rfl _ x g v]
  have h : finish R 13 x = univ.filter (fun y : Col => ∀ b, R.Forest (fun e => y e = b)) := by
    ext y
    simp only [mem_finish,mem_filter,mem_univ,true_and]
    have hc : Compatible 13 x y := fun e he => ((not_le.mpr e.isLt) he).elim
    have he (b : Bool) : partialSet 0 y b = (fun e => y e = b) := by funext e; simp [partialSet]
    simp [Good,he,hc]
  unfold partitions
  rw [h,Nat.card_eq_fintype_card,Fintype.card_subtype]

end Journal.Forests.Small.Count
