import Tower.UniformInertOld

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField Seven.Tower.Primes
noncomputable section

def ScalarEmbeddings (a : Side) :=
  ∀ (l : SquarePlace) (v : Above a l.val), ℚ_[l.val] →+* v.val.L

lemma packet_oldSupport (u v : Bool) : oldPlaces u v ⊆ oldSupport := by
  intro p h
  cases u <;> cases v <;>
    simp only [oldPlaces,oldSupport,ite_true,ite_false,Bool.false_eq_true,List.append_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢ <;> tauto

lemma packet_square_or_late (u v : Bool) {p : ℕ} (hp : p ∈ oldPlaces u v) :
    p ∈ squarePairPlaces ∨ (p = latePrime ∧ v = true) := by
  cases u <;> cases v <;>
    simp only [oldPlaces,squarePairPlaces,latePrime,ite_true,ite_false,Bool.false_eq_true,
      List.append_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,
      and_false,and_true] at hp ⊢ <;> tauto

theorem FullPrimeFamily.old_column {B : Built} (F : FullPrimeFamily B) (a : Side)
    (embed : ScalarEmbeddings a) (u v : Bool) {p : ℕ} (hp : F.family.D.good p) :
    ∀ l, l = 0 ∨ l ∈ oldPlaces u v → localize a l (rat a p) = localize a l (rat a 797) := by
  intro l h
  rcases h with rfl|hl
  · funext φ
    change sqMap φ (cl (p:K a)) = sqMap φ (cl (797:K a))
    rw [sqMap_cl,sqMap_cl,map_natCast,map_ofNat]
    have s : cl (p:ℝ) = 1 := (cl_eq _).mpr (Real.isSquare_iff.mpr (by positivity))
    rw [s,(cl_eq (797:ℝ)).mpr (Real.isSquare_iff.mpr (by positivity))]
  rcases packet_square_or_late u v hl with core|⟨rfl,_⟩
  · have prime := (squarePlace_fact ⟨l,core⟩).out
    cases l with
    | zero => exact (prime.ne_zero rfl).elim
    | succ l =>
      funext w
      let L : SquarePlace := ⟨l+1,core⟩
      let _ : Fact L.val.Prime := squarePlace_fact L
      let e := embed L w
      have eq := congrArg (sqMap e) (F.column_eq hp L.property)
      rw [sqMap_cl,sqMap_cl,map_natCast,map_ofNat] at eq
      change sqMap w.val.embed (cl (p:K a)) = sqMap w.val.embed (cl (797:K a))
      rw [sqMap_cl,sqMap_cl,map_natCast,map_ofNat]
      exact eq
  · have nd : ¬latePrime ∣ p := by
      intro e
      have he := ((Nat.dvd_prime (F.family.D.prime _ hp)).mp e).resolve_left (by decide)
      exact F.family.avoid (show F.family.D.good latePrime from he.symm ▸ hp)
    rw [late_local_rational a nd,late_local_rational a (by decide)]

structure LateKummer (a : Side) (E : OldEvaluation a) where
  finite : ∀ d : ℤ, Finite (E.image d latePrime)
  bound : ∀ d : ℤ, d ≠ 0 → Nat.card (E.image d latePrime) ≤ 2
  branch : ∀ d : ℤ, d ≠ 0 → localize a latePrime (generalBranch a d) ∈ E.image d latePrime

lemma late_not_dvd_packet {B : Built} (F : FullPrimeFamily B) (S : Finset ℕ) :
    ¬latePrime ∣ ∏ i ∈ S, F.family.D.P i * F.family.D.Q i := by
  classical
  have hL : latePrime.Prime := by norm_num
  have fresh (p : ℕ) (hp : F.family.D.good p) : ¬latePrime ∣ p := fun h =>
    F.family.avoid (show F.family.D.good latePrime from
      (((Nat.dvd_prime (F.family.D.prime p hp)).mp h).resolve_left hL.ne_one).symm ▸ hp)
  induction S using Finset.induction_on with
  | empty => simp [hL.not_dvd_one]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,hL.dvd_mul,hL.dvd_mul,not_or,not_or]
    exact ⟨⟨fresh _ (F.family.D.ok (2*i)).1,fresh _ (F.family.D.ok (2*i+1)).1⟩,ih⟩

theorem actual_old_packet {B : Built} (F : FullPrimeFamily B) (a : Side)
    (E : OldEvaluation a) (L : LateKummer a E) (u v : Bool) (S : Finset ℕ) :
    ∀ l, l = 0 ∨ l ∈ oldPlaces u v →
      E.image (baseTwist u v * ↑(∏ i ∈ S, F.family.D.P i * F.family.D.Q i)) l =
        E.image (baseTwist u v * 941257) l := by
  have nd : baseTwist u v ≠ 0 := by cases u <;> cases v <;> decide
  intro p hp
  have h := hp.imp_right (packet_square_or_late u v)
  rcases h with rfl|core|⟨rfl,rfl⟩
  · exact (E.complete_pairs F S _ nd 0 (.inl rfl)).trans (E.archived_pair _ nd 0 (.inl rfl)).symm
  · exact (E.complete_pairs F S _ nd p (.inr core)).trans (E.archived_pair _ nd p (.inr core)).symm
  · let m := ∏ i ∈ S, F.family.D.P i * F.family.D.Q i
    have hm : ¬latePrime ∣ m := late_not_dvd_packet F S
    have hn : m ≠ 0 := fun e => hm (e ▸ dvd_zero _)
    have hn₀ : baseTwist u true * (m:ℤ) ≠ 0 := mul_ne_zero nd (Int.natCast_ne_zero.mpr hn)
    have hn₁ : baseTwist u true * 941257 ≠ 0 := mul_ne_zero nd (by decide)
    let _ := L.finite (baseTwist u true * m)
    let _ := L.finite (baseTwist u true * 941257)
    let _ := L.finite (baseTwist u true)
    exact (late_kummer_transport a u hm _ _ (L.bound _ hn₀) (L.bound _ nd)
      (L.branch _ nd) (L.branch _ hn₀)).trans
      (late_kummer_transport a u (m:=941257) (by decide) _ _ (L.bound _ hn₁) (L.bound _ nd)
        (L.branch _ nd) (L.branch _ hn₁)).symm

#print axioms FullPrimeFamily.old_column
#print axioms actual_old_packet
end
end Seven.Tower.Uniform
