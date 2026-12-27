import Elongation.Integer
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

open Journal.Blocks
namespace Seven.Elongation

instance : Fintype EdgeType :=
  ⟨{.e12,.e13,.e23,.e34,.e24,.e14}, by intro e; cases e <;> simp⟩
abbrev Ground (k t : ℕ) := Fin t × Label k
abbrev Tokens (k : ℕ) := Fin 3 ⊕ Fin (2*k-3)
abbrev Samples (k : ℕ) := Tokens k × Fin (k-1)
variable {k t a b : ℕ}
open scoped Classical
noncomputable section

def count (s : Ground k t → Prop) (i : Fin t) : Counts :=
  fun e => ∑ j : Fin (multiplicity k e), if s (i,⟨e,j⟩) then 1 else 0

def mass {E : Type} [Fintype E] (s : E → Prop) : ℕ := ∑ e, if s e then 1 else 0

def valid (a b : ℕ) (s : Ground k t → Prop) : Prop :=
  sumFin (fun i => gNullity (count s i)) ≤ a ∧
  sumFin (fun i => hNullity (count s i)) ≤ b

lemma sixsum (f : Counts) : (∑ i, f i) = size f := by
  change (∑ i ∈ ({.e12,.e13,.e23,.e34,.e24,.e14} : Finset EdgeType), f i) = _
  simp [size, add_assoc]

lemma mass_eq (s : Ground k t → Prop) :
    mass s = sumFin (fun i => size (count s i)) := by
  simp only [mass, Fintype.sum_prod_type, Fintype.sum_sigma, sumFin_eq, ← sixsum, count]

lemma card_ground (hk : 2 ≤ k) : Fintype.card (Ground k t) = 3*k*t := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  have card (e : EdgeType) : Fintype.card (Fin (multiplicity k e)) = multiplicity k e := Fintype.card_fin _
  have he : (∑ e : EdgeType, Fintype.card (Fin (multiplicity k e))) =
      ∑ e : EdgeType, multiplicity k e := Finset.sum_congr rfl fun e _ => card e
  rw [he,sixsum]
  simp only [size,multiplicity]
  rw [show 1 + 1 + 1 + (k-1) + (k-1) + (k-1) = 3*k by omega, Nat.mul_comm]

lemma mass_cap (hk : 2 ≤ k) (s : Ground k t → Prop) (h : valid a b s) :
    mass s ≤ min (3*k*t) (3*t+min a b) := by
  apply le_min
  · rw [← card_ground (t:=t) hk,Fintype.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro i _
    split <;> omega
  rw [mass_eq]
  have ha := sumFin_le (fun i => gcap (count s i))
  have hb := sumFin_le (fun i => hcap (count s i))
  rw [sumFin_add,sumFin_const,Nat.mul_comm t] at ha hb
  obtain ⟨hg,hh⟩ := h
  omega

def center : Tokens k → Vertex
  | .inl i => if i.val = 0 then .v1 else if i.val = 1 then .v2 else .v3
  | .inr _ => .v4

def pick (j : Fin (k-1)) : (e : EdgeType) → Fin (multiplicity k e)
  | .e12 | .e13 | .e23 => (0 : Fin 1)
  | .e34 | .e24 | .e14 => j

def stars (x : Samples k) (z : Ground k t) : Prop :=
  z.2.1.incident (center x.1) = true ∧ z.2.2 = pick x.2 z.2.1

lemma star_count (x : Samples k) (i : Fin t) :
    count (stars x) i = (Support.star (center x.1)).counts := by
  funext e
  have eq : (Support.star (center x.1)).counts e =
      if e.incident (center x.1) then 1 else 0 := by
    generalize center x.1 = v
    cases e <;> cases v <;> decide
  rw [eq]
  by_cases h : e.incident (center x.1) = true <;> simp [count, stars, h]

lemma star_mass (x : Samples k) :
    mass (stars x : Ground k t → Prop) = 3*t := by
  have eq (v : Vertex) : size (Support.star v).counts = 3 := by cases v <;> decide
  simp only [mass_eq,star_count,eq,sumFin_const,Nat.mul_comm t]

lemma sample_count (hk : 2 ≤ k) : Fintype.card (Samples k) = k * (2*(k-1)) := by
  simp only [Samples,Tokens,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  rw [show 3+(2*k-3) = 2*k by omega]
  ring

lemma token_incidence (hk : 2 ≤ k) (e : EdgeType) :
    (∑ v : Tokens k, if e.incident (center v) then 1 else 0 : ℕ) =
      match e with
      | .e12 | .e13 | .e23 => 2
      | .e34 | .e24 | .e14 => 2*(k-1) := by
  rw [Fintype.sum_sum_type,Fin.sum_univ_three]
  cases e <;> simp [center, EdgeType.incident,EdgeType.ends] <;> omega

lemma star_frequency (hk : 2 ≤ k) (z : Ground k t) :
    (∑ x : Samples k, if stars x z then 1 else 0 : ℕ) = 2*(k-1) := by
  obtain ⟨i,e,j⟩ := z
  let hit (v : Tokens k) : ℕ := if e.incident (center v) then 1 else 0
  let copies (q : Fin (k-1)) : ℕ := if j = pick q e then 1 else 0
  have fac (v : Tokens k) (q : Fin (k-1)) :
      (if stars (v,q) (i,⟨e,j⟩) then 1 else 0 : ℕ) = hit v * copies q := by
    simp only [stars,hit,copies]
    by_cases h : e.incident (center v) = true <;> simp [h]
  rw [Fintype.sum_prod_type]
  simp only [fac,← Finset.mul_sum,← Finset.sum_mul]
  unfold hit
  rw [token_incidence hk]
  clear fac
  unfold copies
  have left (u : Fin 1) :
      2 * (∑ _ : Fin (k-1), (if u = (0 : Fin 1) then 1 else 0 : ℕ)) = 2*(k-1) := by
    rw [Subsingleton.elim u 0]; simp
  have right (u : Fin (k-1)) :
      2*(k-1) * (∑ i : Fin (k-1), (if u = i then 1 else 0 : ℕ)) = 2*(k-1) := by
    simp
  cases e
  · exact left j
  · exact left j
  · exact left j
  · exact right j
  · exact right j
  · exact right j

private lemma full_rank (v : Vertex) (u : Counts)
    (h : ∀ e, (Support.star v).counts e ≤ u e) :
    gRank u = 3 ∧ hRank u = 3 := by
  have sub (e : EdgeType) : (Support.star v).has e = true → (Support.ofCounts u).has e = true := by
    intro he
    rw [Support.has_ofCounts, decide_eq_true_eq]
    have eq : (Support.star v).counts e = 1 := by
      generalize Support.star v = s at *
      unfold Support.counts
      rw [he]
      rfl
    have he' := h e
    omega
  have all (v : Vertex) (s : Support)
      (h : ∀ e, (Support.star v).has e = true → s.has e = true) :
      s.rank = 3 := by
    obtain ⟨i,j,k,l,m,n⟩ := s
    have h1 := h .e12
    have h2 := h .e13
    have h3 := h .e23
    have h4 := h .e34
    have h5 := h .e24
    have h6 := h .e14
    clear h
    cases v <;> simp [Support.star, Support.ofFn, Support.has, EdgeType.incident,
       EdgeType.ends] at h1 h2 h3 h4 h5 h6 <;> subst_vars <;>
       (repeat' first | cases i | cases j | cases k | cases l | cases m | cases n) <;> decide
  refine ⟨all _ _ sub,?_⟩
  have positive (j : Matching) : 0 < matchingSize u j := by
    have he := Support.star_matchingSize v j
    have hl : matchingSize (Support.star v).counts j ≤ matchingSize u j := by
      cases j <;> exact Nat.add_le_add (h _) (h _)
    omega
  unfold hRank
  simp only [decide_eq_true (positive _)]
  rfl

theorem valid_extension (x : Samples k) (s : Ground k t → Prop)
    (sub : ∀ e, stars x e → s e) (hs : mass s ≤ 3*t + min a b) : valid a b s := by
  have ranks (i : Fin t) : gRank (count s i) = 3 ∧ hRank (count s i) = 3 := by
    apply full_rank (center x.1)
    rw [← star_count x i]
    intro e
    apply Finset.sum_le_sum
    intro j _
    by_cases he : stars x (i,⟨e,j⟩)
    · simp [he,sub _ he]
    · simp [he]
  have le (i : Fin t) : 3 ≤ size (count s i) := (ranks i).1 ▸ gRank_le_size _
  have he : sumFin (fun i => size (count s i) - 3) + t*3 = mass s := by
    rw [mass_eq,← sumFin_const t 3,← sumFin_add]
    exact sumFin_congr fun i => Nat.sub_add_cancel (le i)
  unfold valid gNullity hNullity
  simp only [(ranks _).1,(ranks _).2]
  omega

end
end Seven.Elongation
