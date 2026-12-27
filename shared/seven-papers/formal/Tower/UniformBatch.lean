import Tower.UniformPrime

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Tower.Primes Seven.Tower.SignAction NumberField
noncomputable section

variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]

structure PrimeFamily (B : FieldInputs N) where
  D : Data
  gen : ℕ → Global.O .B
  side_eq : D.side = side
  edge_eq : D.edge = fun p => cross (gen p)
  seedP : gen 797 = FirstPair.gammaP
  seedQ : gen 1181 = FirstPair.gammaQ
  avoid : ¬D.good 85121
  large : ∀ p, D.good p → p = 797 ∨ p = 1181 ∨ 85121 < p
  arithmetic : ∀ p, D.good p →
    Norm.Signs p ∧ Algebra.norm ℚ (gen p).val = (p:ℚ)^2 ∧ gen p ∣ (p:Global.O .B) ∧
    FirstPair.SquareAt (FirstPair.principal (gen p)) FirstPair.theta
  ray : ∀ p, D.good p → ∀ V ∈ B.places, V.same (gen p) (initial (side p))
  mark_bit : ∀ p, D.good p → ∀ x : Global.O .B,
    (∃ r : O, r.val ∈ N ∧ r^2 = value B.incl x) →
    ¬(p:ℤ) ∣ Algebra.norm ℤ x → ¬(seed (side p):ℤ) ∣ Algebra.norm ℤ x →
    nonsquare (FirstPair.principal (gen p)) x =
      nonsquare (FirstPair.principal (initial (side p))) x
  cross_bit : ∀ p q, D.good p → D.good q → p ≠ q →
    D.edge p q = nonsquare (FirstPair.principal (gen q)) (gen p)

/-- Assemble the prime system from one choice of ray representatives.
The witnesses retained on output identify the Frobenius set and the
representatives with the ones used to construct the edges. -/
def assembleFamily (B : FieldInputs N) (T : SeedInput N) (incl : T.incl = B.incl)
    (a : ℕ → Global.O .B) (ha : ∀ p, T.fixed.admissible p (a p) B.places)
    (ch : Chebotarev) : {F : PrimeFamily B // F.gen = a ∧ F.D.good = T.fixed.good} := by
  have unram : T.fixed.Unramified := fun p hp => B.unramified p hp.1 hp.2.1
  have presents (p : ℕ) (h : T.fixed.good p) := ((ha p).2.2 h).1
  have norm (p : ℕ) (h : T.fixed.good p) :=
    (T.fixed.realize unram h (presents p h)).1
  let G : Generators T.fixed := ⟨a,(ha _).1 rfl,(ha _).2.1 rfl,norm,
    fun p h => (T.fixed.realize unram h (presents p h)).2⟩
  let R : Reciprocity G := {
    places := B.places
    old := by
      intro p hp V hV
      have seed_eq : G.a (seed (side p)) = initial (side p) := by
        cases side p
        · exact G.initialP
        · exact G.initialQ
      rw [seed_eq]
      exact ((ha p).2.2 hp).2 V hV
    formula := by
      intro p q hp hq
      by_cases e : p = q
      · subst q
        obtain ⟨I,above,card⟩ := T.fixed.raw hp (presents p hp)
        rw [B.symbols.diag (G.a p) p hp.1 (T.fixed.good_big hp) I above card,Bool.xor_self]
      · exact T.fixed.hilbert B.symbols hp hq e (presents p hp) (presents q hq) (norm p hp) (norm q hq) }
  let F := R.data ch
  have incl' : T.fixed.incl = B.incl := incl
  have theta : T.fixed.HasRoot FirstPair.theta := by
    unfold Fixed.HasRoot
    rw [incl']
    exact B.thetaRoot
  refine ⟨⟨F,a,rfl,rfl,G.initialP,G.initialQ,R.avoid ch,fun _ hp => hp.2.1,?_,
    fun p hp => ((ha p).2.2 hp).2,?_,?_⟩,rfl,rfl⟩
  · intro p hp
    obtain ⟨P,h,e⟩ := presents p hp
    refine ⟨T.fixed.signs B.r33 hp,norm p hp,Ideal.mem_span_singleton.mp
      (T.fixed.raw hp (presents p hp)).2.1,?_⟩
    rw [← e]
    exact T.fixed.marked T.anchored theta hp h
  · intro p hp x root nd ns
    obtain ⟨P,h,e⟩ := presents p hp
    rw [← e]
    apply T.fixed.old_symbol T.anchored hp h _ nd ns
    unfold Fixed.HasRoot
    rw [incl']
    exact root
  · intro p q hp hq hne
    obtain ⟨P,h,e⟩ := presents q hq
    change cross (a p) q = _
    rw [← e]
    exact T.fixed.cross_nonsq h hq.1 (T.fixed.good_big hq) hp.1 hne _ (norm p hp)

def chooseFamily (B : FieldInputs N) (ch : Chebotarev) : PrimeFamily B := by
  apply Classical.choice
  obtain ⟨T,incl⟩ := start N B.incl B.inside B.cyclo
  have unram : T.fixed.Unramified := fun p hp => B.unramified p hp.1 hp.2.1
  choose a ha using T.fixed.tune unram T.anchored (B.ray T incl)
  exact ⟨(assembleFamily B T incl a ha ch).val⟩

namespace PrimeFamily
variable {B : FieldInputs N} (F : PrimeFamily B)

lemma old_fresh {ps : List ℕ} (bound : ∀ p ∈ ps, p < 797 ∨ p = 85121)
    {p : ℕ} (good : F.D.good p) (large : 797 ≤ p) : p ∉ ps := by
  intro hp
  rcases bound p hp with small | rfl
  · omega
  · exact F.avoid good

lemma prime_large {p : ℕ} (hp : F.D.good p) : 797 ≤ p := by
  rcases F.large p hp with rfl | rfl | h <;> omega

theorem inert (p : ℕ) (hp : F.D.good p) : Prime (p : Global.O .J) := by
  let _ : Fact p.Prime := ⟨F.D.prime p hp⟩
  exact inert_J (F.arithmetic p hp).1

def split (p : ℕ) (hp : F.D.good p) : Split p (F.gen p) := by
  let _ : Fact p.Prime := ⟨F.D.prime p hp⟩
  exact Classical.choice (split_B (F.arithmetic p hp).1 (F.arithmetic p hp).2.2.1
    (F.arithmetic p hp).2.1)

variable {n : ℕ} (e : Fin n ↪o ℕ)

theorem batch {ps : List ℕ} (fresh : ∀ p, F.D.good p → p ∉ ps) : Batch ps (family F.D e) :=
  ⟨fun i => F.D.prime _ (family_ok F.D e i).1, family_injective F.D e,
    fun i => fresh _ (family_ok F.D e i).1⟩

theorem old_batch {ps : List ℕ} (bound : ∀ p ∈ ps, p < 797 ∨ p = 85121) :
    Batch ps (family F.D e) :=
  F.batch e fun _ hp => F.old_fresh bound hp (F.prime_large hp)

theorem paired_inert (i : Index n) : Prime (family F.D e i : Global.O .J) :=
  F.inert _ (family_ok F.D e i).1

def paired_split (i : Index n) : Split (family F.D e i) (F.gen (family F.D e i)) :=
  F.split _ (family_ok F.D e i).1

end PrimeFamily

#print axioms chooseFamily
#print axioms PrimeFamily.paired_split
end
end Seven.Tower.Uniform
