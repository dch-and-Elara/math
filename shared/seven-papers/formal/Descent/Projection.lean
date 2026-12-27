import Descent.Model

namespace Seven.Descent

/-- The ordered list of products used by descent.py, expressed as XOR of squareclass masks. -/
def extendSpan (span : List ℕ) (v : ℕ) : List ℕ :=
  if v ∈ span then span else span ++ span.map (fun x => v ^^^ x)

def spanOf (vs : List ℕ) : List ℕ := vs.foldl extendSpan [0]

def quotientCoordinate (span : List ℕ) (dim v : ℕ) : ℕ :=
  span.idxOf v >>> dim

theorem quotient_low_bits (n v : ℕ) : v >>> n = 0 ↔ v < 2^n := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  simp

theorem quotient_xor (n u v : ℕ) :
    (u ^^^ v) >>> n = (u >>> n) ^^^ (v >>> n) := Nat.shiftRight_xor_distrib

/-- Ordered coordinates of an elementary abelian 2-group of masks. -/
structure SpanLaw (s : List ℕ) : Prop where
  zero : 0 ∈ s
  nodup : s.Nodup
  size : ∃ k : ℕ, s.length = 2^k
  add : ∀ x ∈ s, ∀ y ∈ s, x ^^^ y ∈ s ∧ s.idxOf (x ^^^ y) = s.idxOf x ^^^ s.idxOf y

theorem xor_injective (a : ℕ) : Function.Injective (fun x => a ^^^ x) := by
  intro x y h
  have e := congrArg (fun v => a ^^^ v) h
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using e

private theorem xor_idx (s : List ℕ) (v x : ℕ) :
    (s.map (fun y => v ^^^ y)).idxOf (v ^^^ x) = s.idxOf x := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.map_cons]
    by_cases h : a = x
    · subst a
      simp
    · rw [List.idxOf_cons_ne _ (show v ^^^ a ≠ v ^^^ x from fun he => h (xor_injective v he)), List.idxOf_cons_ne _ h, ih]

private theorem highBit {a k : ℕ} (h : a < 2^k) : 2^k + a = 2^k ^^^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  conv_lhs => rw [← Nat.mul_one (2^k), Nat.testBit_two_pow_mul_add _ h]
  by_cases hi : i < k
  · simp [hi, (ne_of_lt hi).symm]
  · have hz : a.testBit i = false := by
      have hh := Nat.testBit_two_pow_mul_add 0 h i
      simpa [hi] using hh
    have hu := Nat.testBit_two_pow_mul_add 1 (show 0 < 2^k by positivity) i
    simpa [hi,hz] using hu.symm

theorem SpanLaw.extend {s : List ℕ} (h : SpanLaw s) (v : ℕ) :
    SpanLaw (extendSpan s v) := by
  unfold extendSpan
  split
  · exact h
  rename_i hv
  obtain ⟨k, hk⟩ := h.size
  let t := s ++ s.map (fun x => v ^^^ x)
  have apart (x : ℕ) (hx : x ∈ s) : v ^^^ x ∉ s := by
    intro hh
    apply hv
    simpa [Nat.xor_assoc] using (h.add _ hh x hx).1
  have low (x : ℕ) (hx : x ∈ s) : x ∈ t ∧ t.idxOf x = s.idxOf x :=
    ⟨List.mem_append_left _ hx, List.idxOf_append_of_mem hx⟩
  have high (x : ℕ) (hx : x ∈ s) :
      v ^^^ x ∈ t ∧ t.idxOf (v ^^^ x) = 2^k ^^^ s.idxOf x := by
    refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩), ?_⟩
    rw [show t = _ from rfl, List.idxOf_append_of_notMem (apart _ hx), xor_idx, hk]
    exact highBit (hk ▸ List.idxOf_lt_length_of_mem hx)
  refine ⟨(low _ h.zero).1, ?_, ⟨k+1, by simp [hk,pow_succ, Nat.mul_two]⟩, ?_⟩
  · refine List.nodup_append.mpr ⟨h.nodup,h.nodup.map (xor_injective v),?_⟩
    intro a ha b hb he
    subst b
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact apart _ hx ha
  · intro x hx y hy
    change x ^^^ y ∈ t ∧ t.idxOf (x ^^^ y) = t.idxOf x ^^^ t.idxOf y
    rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
    · obtain ⟨hm,he⟩ := h.add x hx y hy
      exact ⟨(low _ hm).1, by rw [(low _ hm).2, (low _ hx).2, (low _ hy).2, he]⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      obtain ⟨hm,he⟩ := h.add x hx z hz
      rw [show x ^^^ (v ^^^ z) = v ^^^ (x ^^^ z) by rw [← Nat.xor_assoc, Nat.xor_comm x v, Nat.xor_assoc]]
      refine ⟨(high _ hm).1, ?_⟩
      rw [(high _ hm).2, (low _ hx).2, (high _ hz).2, he, ← Nat.xor_assoc, Nat.xor_comm (2^k), Nat.xor_assoc]
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hm,he⟩ := h.add z hz y hy
      rw [Nat.xor_assoc]
      exact ⟨(high _ hm).1, by rw [(high _ hm).2,(high _ hz).2,(low _ hy).2,he,Nat.xor_assoc]⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      obtain ⟨hm,he⟩ := h.add z hz a ha
      have cancel (b c d : ℕ) : (b ^^^ c) ^^^ (b ^^^ d) = c ^^^ d := by
        rw [Nat.xor_comm b c, Nat.xor_assoc, ← Nat.xor_assoc b b d, Nat.xor_self, Nat.zero_xor]
      rw [cancel]
      exact ⟨(low _ hm).1, by rw [(low _ hm).2,(high _ hz).2,(high _ ha).2,he,cancel]⟩

theorem SpanLaw.fold {s : List ℕ} (h : SpanLaw s) (vs : List ℕ) :
    SpanLaw (vs.foldl extendSpan s) := by
  induction vs generalizing s with
  | nil => exact h
  | cons v vs ih => exact ih (h.extend v)

theorem spanLaw (vs : List ℕ) : SpanLaw (spanOf vs) := by
  have hz : SpanLaw [0] := by
    refine ⟨by simp,by simp,⟨0,rfl⟩,?_⟩
    simp
  exact hz.fold vs

theorem prefix_fold (s vs : List ℕ) : s <+: vs.foldl extendSpan s := by
  induction vs generalizing s with
  | nil => exact List.prefix_refl _
  | cons v vs ih =>
    apply List.IsPrefix.trans _ (ih (extendSpan s v))
    unfold extendSpan
    split
    · exact List.prefix_refl _
    · exact List.prefix_append _ _

/-- The kernel and additivity are proved uniformly for all input lists. -/
def LocalRow.projectCheck (row : LocalRow) (w g labels : List ℕ) : Bool :=
  let initial := spanOf w
  let full := g.foldl extendSpan initial
  let q := quotientCoordinate full row.dimension
  decide (initial.length = 2^row.dimension ∧ g.map q = row.quotient ∧
    labels.map full.idxOf = row.named) &&
    labels.all (fun v => decide (v ∈ initial))

structure Projected (row : LocalRow) (w g labels : List ℕ) : Prop where
  witnessCount : (spanOf w).length = 2^row.dimension
  quotient : g.map (quotientCoordinate (g.foldl extendSpan (spanOf w)) row.dimension) =
    row.quotient
  named : labels.map (g.foldl extendSpan (spanOf w)).idxOf = row.named
  namedInSpan : ∀ v ∈ labels, v ∈ spanOf w
  zeroIff : ∀ v ∈ g.foldl extendSpan (spanOf w),
    quotientCoordinate (g.foldl extendSpan (spanOf w)) row.dimension v = 0 ↔ v ∈ spanOf w
  add : ∀ u ∈ g.foldl extendSpan (spanOf w), ∀ v ∈ g.foldl extendSpan (spanOf w),
    u ^^^ v ∈ g.foldl extendSpan (spanOf w) ∧
      quotientCoordinate (g.foldl extendSpan (spanOf w)) row.dimension (u ^^^ v) =
        quotientCoordinate (g.foldl extendSpan (spanOf w)) row.dimension u ^^^
          quotientCoordinate (g.foldl extendSpan (spanOf w)) row.dimension v

theorem LocalRow.projectCheck_sound {row : LocalRow} {w g labels : List ℕ}
    (h : row.projectCheck w g labels = true) : Projected row w g labels := by
  obtain ⟨hd, hn⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hs, hg, hl⟩ := of_decide_eq_true hd
  refine ⟨hs, hg, hl, ?_, ?_, ?_⟩
  · exact fun v hv => of_decide_eq_true (List.all_eq_true.mp hn v hv)
  · intro v _
    rw [quotientCoordinate, quotient_low_bits, ← hs]
    exact ((prefix_fold (spanOf w) g).mem_iff_idxOf_lt_length v).symm
  · intro u hu v hv
    obtain ⟨hm,he⟩ := ((spanLaw w).fold g).add u hu v hv
    exact ⟨hm, by simp only [quotientCoordinate, he, quotient_xor]⟩

end Seven.Descent
