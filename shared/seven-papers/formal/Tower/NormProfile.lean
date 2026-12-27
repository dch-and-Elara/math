import Tower.NormExtension
import Tower.NormFuture
import Tower.NormRamified
import Tower.NormTransfer
import Tower.Quadratic

open NumberField
namespace Seven.Tower.Norm
open Primes Seven.Tower.Order
noncomputable section
attribute [local instance] Primes.Data.normNumberField
variable {D : Data} {n : ℕ} {V : Type} [Fintype V] {A B U : Type}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]

namespace Step
variable (S : Step D n V A B U)

/-- Zero denotes infinity, as in the descent archive. -/
def over (v : V) (p : ℕ) : Prop :=
  match S.support.label v with
  | .inl _ => p = 0
  | .inr w => w.val.maximalIdeal.asIdeal.LiesOver (Data.primeZ p)

def atIdeal (v : V) (I : Ideal (𝓞 (D.K n))) : Prop :=
  match S.support.label v with
  | .inl _ => False
  | .inr w => w.val.maximalIdeal.asIdeal = I

def negligible (v : V) : Prop :=
  (S.places v).Outside ∨
  ∃ i : Fin 4, (i = 1 ∨ i = 2) ∧ S.over v (![0,2,11,71] i) ∧ (S.places v).Tested (bRow i)

theorem negligible_one (v : V) (h : S.negligible v) : (S.places v).idx = 1 := by
  rcases h with h|⟨i,hi,_,ht⟩
  · exact (S.places v).outside_index h
  · rw [(S.places v).tested_index _ ht,b_table]
    rcases hi with rfl|rfl <;> rfl

def covers {W : Type} (e : W ↪ V) : Prop :=
  ∀ v ∉ Set.range e, S.negligible v

theorem core {W : Type} [Fintype W] (e : W ↪ V) (h : S.covers e) :
    (∏ v, (S.places v).idx) = ∏ i, (S.places (e i)).idx :=
  (Fintype.prod_of_injective e e.injective _ _ (fun v hv => S.negligible_one v (h v hv))
    (fun _ => rfl)).symm

def First (S : Step D 0 V A B U) (b : Bool) : Prop :=
  ∃ e : Fin 6 ↪ V, S.covers e ∧ ∀ i,
    S.over (e i) (![0,2,3,11,71,79] i) ∧
    ((S.places (e i)).Tested (aRow b i) ∨
      ((aRow b i).ratio = 1 ∧ (S.places (e i)).Outside))

def Second (S : Step D 1 V A B U) : Prop :=
  ∃ e : (D.Places 1 19 ⊕ D.Places 1 85121) ↪ V, S.covers e ∧
    (∀ w, S.atIdeal (e (.inl w)) w.val ∧ (S.places (e (.inl w))).Tested (bRam false)) ∧
    (∀ w, S.atIdeal (e (.inr w)) w.val ∧ (S.places (e (.inr w))).Tested (bRam true))

def Fresh (j p : ℕ) (L : Local) (D : Data) : Prop :=
  (Data.primeZ p).ramificationIdxIn (𝓞 (D.K (j+3))) = 2 →
  L.Good p (D.residue (j+3) p)

def Higher (j : ℕ) (S : Step D (j+2) V A B U) : Prop :=
  ∃ e : (D.Places (j+2) (D.P j) ⊕ D.Places (j+2) (D.Q j)) ↪ V, S.covers e ∧
    (∀ w, S.atIdeal (e (.inl w)) w.val ∧
      Fresh j (D.P j) (S.places (e (.inl w))) D) ∧
    (∀ w, S.atIdeal (e (.inr w)) w.val ∧
      Fresh j (D.Q j) (S.places (e (.inr w))) D)

theorem indices_a (S : Step D 0 V A B U) (b : Bool) (h : S.First b) :
    ∏ v, (S.places v).idx = 2^4 := by
  obtain ⟨e,he,hv⟩ := h
  rw [S.core e he]
  have ha (i) : (S.places (e i)).idx = ![4,1,1,1,2,2] i := by
    rw [← a_table b i]
    rcases (hv i).2 with h | ⟨hr,h⟩
    · exact (S.places (e i)).tested_index _ h
    · exact ((S.places (e i)).outside_index h).trans hr.symm
  simp_rw [ha]
  decide +kernel

theorem indices_b (S : Step D 1 V A B U) (avoid : ¬ D.good 85121) (h : S.Second) :
    ∏ v, (S.places v).idx = 2^4 := by
  obtain ⟨e,he,hp,hq⟩ := h
  have c := (D.base_split avoid 19 (.inl rfl)).2.2
  have d := (D.base_split avoid 85121 (.inr rfl)).2.2
  have := Nat.finite_of_card_ne_zero (c.trans_ne (by decide))
  have := Nat.finite_of_card_ne_zero (d.trans_ne (by decide))
  let _ := Fintype.ofFinite (D.Places 1 19)
  let _ := Fintype.ofFinite (D.Places 1 85121)
  have a (w) := ((S.places (e (.inl w))).tested_index _ (hp w).2).trans (b_ram false)
  have b (w) := ((S.places (e (.inr w))).tested_index _ (hq w).2).trans (b_ram true)
  rw [S.core e he,Fintype.prod_sum_type]
  simp only [a,b,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,c,d]
  rfl

def contribution (D : Data) (j : ℕ) : ℕ :=
  ramified j (D.residue (j+2) (D.P j)) + ramified j (D.residue (j+2) (D.Q j))

theorem contribution_eq (D : Data) (j : ℕ) : contribution D j = 2^(j+3) := by
  rw [contribution,ramified_eq _ _ (D.residue_one_two _ _ (D.prP j)),
    ramified_eq _ _ (D.residue_one_two _ _ (D.prQ j)),pow_succ _ (j+2),mul_two]

set_option maxHeartbeats 900000 in
theorem indices_higher (j : ℕ) (S : Step D (j+2) V A B U)
    (avoid : ¬ D.good 85121) (signs : Signs (D.P j) ∧ Signs (D.Q j)) (h : S.Higher j) :
    ∏ v, (S.places v).idx = 2^(contribution D j) := by
  obtain ⟨e,he,hp,hq⟩ := h
  have pp := D.at_new avoid j (2*j) le_rfl
  have qq := D.at_new avoid j (2*j+1) (by omega)
  let _ : Fintype (D.Places (j+2) (D.P j)) :=
    Fintype.ofInjective (fun w => e (.inl w)) (fun _ _ h => Sum.inl.inj (e.injective h))
  let _ : Fintype (D.Places (j+2) (D.Q j)) :=
    Fintype.ofInjective (fun w => e (.inr w)) (fun _ _ h => Sum.inr.inj (e.injective h))
  have hr := D.at_pair_upper avoid j
  have gP (w) := (hp w).2 hr.1
  have gQ (w) := (hq w).2 hr.2
  simp only [(D.new_upper avoid j _ (.inl rfl)).1] at gP
  simp only [(D.new_upper avoid j _ (.inr rfl)).1] at gQ
  have a (w) := (S.places (e (.inl w))).good_index _ _ signs.1 pp.2.1 (gP w)
  have b (w) := (S.places (e (.inr w))).good_index _ _ signs.2 qq.2.1 (gQ w)
  rw [S.core e he,Fintype.prod_sum_type]
  simp only [a,b,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    ← pow_mul,← pow_add]
  rw [contribution,ramified,ramified,Data.P,Data.Q,pp.2.2,qq.2.2]
  congr 1
  exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)

end Step
end
#print axioms Step.indices_a
#print axioms Step.indices_b
#print axioms Step.indices_higher
end Seven.Tower.Norm
