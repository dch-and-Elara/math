import Tower.RaySquares
namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField Seven.Tower.Primes.Data
noncomputable section
local notation "d" => Seven.Descent.FirstPair.radical
variable {N : IntermediateField ℚ L} [IsGalois ℚ N]
  (ι : K →ₐ[ℚ] L) (inside : ∀ x, ι x ∈ N) {p : ℕ} {P : Ideal O} {σ : Aut}

omit [IsGalois ℚ N] in
lemma move_radical {a : 𝓞 K} [Fact p.Prime] [Fact (¬IsSquare (3:ZMod p))]
    (r : Reduction p a) (ns : (w p)^p ≠ w p)
    (h : AtPrime N p P σ) (hs : ι d ∈ N)
    (m : P.comap (reduceTo ι) = principal a) : σ (ι d) = -ι d := by
  have e : (σ (ι d))^2 = (ι d)^2 := by
    rw [← map_pow,← map_pow,radical_sq,map_ofNat,map_ofNat]
  apply (eq_or_eq_neg_of_sq_eq_sq _ _ e).resolve_left
  intro he
  have h1 : s^p - s ∈ principal a := by
    rw [← m,Ideal.mem_comap,map_sub,map_pow,← Ideal.Quotient.eq,map_pow]
    exact (h.2.2 (reduceTo ι s) (reduceTo ι s) hs he.symm).symm
  have hc := (r.map_zero_iff _).mpr (Ideal.mem_span_singleton.mp h1)
  rw [map_sub,map_pow,r.map_s,sub_eq_zero] at hc
  exact ns hc

lemma seed_move {a : 𝓞 K} [Fact p.Prime] [Fact (¬IsSquare (3:ZMod p))]
    (r : Reduction p a) (ns : (w p)^p ≠ w p)
    (nr : 1 - r.map z ≠ r.map z)
    (h : AtPrime N p P σ) (stable : ι root ∈ N) (hs : ι d ∈ N)
    (m : P.comap (reduceTo ι) = principal a) :
    σ (ι d) = -ι d ∧ ∀ x, σ (σ (ι x)) = ι x := by
  have flip := move_radical ι r ns h hs m
  have back : σ (σ (ι d)) = ι d := by rw [flip,map_neg,flip,neg_neg]
  have hr : σ (σ (ι root)) = ι root := by
    have eq : (σ (σ (ι root)))^2 = σ (σ (ι root)) + 2*ι d - 3 := by
      rw [← map_pow,← map_pow,← map_pow,root_sq]
      simp only [map_add,map_sub,map_mul,map_ofNat,back]
    have base : (ι root)^2 = ι root + 2*ι d - 3 := by
      rw [← map_pow,root_sq,map_sub,map_add,map_mul,map_ofNat,map_ofNat]
    have h0 : (σ (σ (ι root))-ι root)*(σ (σ (ι root))-(1-ι root)) = 0 := by
      linear_combination eq-base
    rcases mul_eq_zero.mp h0 with h0|h0
    · exact sub_eq_zero.mp h0
    have h2 : 1-z-z^(p*p) ∈ principal a := by
      rw [← m,Ideal.mem_comap,map_sub,map_pow,← Ideal.Quotient.eq,map_pow]
      have ex : reduceTo ι (1-z) = act σ (act σ (reduceTo ι z)) := by
        rw [map_sub,map_one]
        exact Subtype.ext (sub_eq_zero.mp h0).symm
      rw [ex]
      exact h.two stable (closed σ stable)
    have he := (r.map_zero_iff _).mpr (Ideal.mem_span_singleton.mp h2)
    rw [map_sub,map_sub,map_one,map_pow,sub_eq_zero] at he
    apply (nr _).elim
    rw [he]
    have hp : Nat.Prime p := Fact.out
    let _ : Finite (k p) := (Nat.card_pos_iff.mp (by rw [residue_card]; exact pow_pos hp.pos _ : 0 < Nat.card (k p))).2
    let _ := Fintype.ofFinite (k p)
    rw [← pow_two,← residue_card,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  refine ⟨flip,fun x => ?_⟩
  rw [full_coord x,base_coord,base_coord]
  simp [back,hr]

lemma w_move [Fact p.Prime] [ns : Fact (¬IsSquare (3:ZMod p))] (odd : Odd p) :
    (w p)^p ≠ w p := by
  intro eq
  have hn : (3:ZMod p) ≠ 0 := by
    intro h
    exact ns.out (h.symm ▸ IsSquare.zero)
  have hw : w p ≠ 0 := by
    intro h
    have e := congrArg (fun a : k p => a.im) h
    exact one_ne_zero (α := ZMod p) e
  have sq : (w p)^2 = algebraMap (ZMod p) (k p) 3 := by
    ext <;> simp [pow_two,w,← QuadraticAlgebra.C_eq_algebraMap]
  apply ns.out
  rw [ZMod.euler_criterion p hn]
  apply (algebraMap (ZMod p) (k p)).injective
  rw [map_pow,map_one,← sq,← pow_mul]
  apply mul_right_cancel₀ hw
  have he : 2*(p/2)+1 = p := by obtain ⟨b,hb⟩ := odd; omega
  rw [← pow_succ,he,eq,one_mul]

structure SeedInput (N : IntermediateField ℚ L) where
  incl : K →ₐ[ℚ] L
  inside : ∀ x, incl x ∈ N
  frob : Bool → Aut
  chosen : ∀ c, ∃ P : Ideal O, AtPrime N (seed c) P (frob c) ∧
    P.comap (reduceTo incl) = principal (initial c)
  root19 : ∃ z : O, IsPrimitiveRoot z 19 ∧ z.val ∈ N

namespace SeedInput
variable (D : SeedInput N)

theorem blocks (c : Bool) : D.frob c (D.incl d) = -D.incl d ∧
    ∀ x, D.frob c (D.frob c (D.incl x)) = D.incl x := by
  obtain ⟨P,h,m⟩ := D.chosen c
  cases c
  · exact seed_move D.incl P₀ (w_move ⟨398,rfl⟩) (by rw [P₀_z];decide +kernel)
      h (D.inside _) (D.inside _) m
  · exact seed_move D.incl Q₀ (w_move ⟨590,rfl⟩) (by rw [Q₀_z];decide +kernel)
      h (D.inside _) (D.inside _) m

def fixed : Fixed N where
  incl := D.incl
  inside := D.inside
  frob := D.frob
  atSeed c := let ⟨P,h,_⟩ := D.chosen c; ⟨P,h⟩
  flip c := (D.blocks c).1
  invol c := (D.blocks c).2
  root19 := D.root19

theorem anchored : D.fixed.Anchored := D.chosen

end SeedInput
#print axioms SeedInput.fixed
end
end Seven.Tower.SignAction
