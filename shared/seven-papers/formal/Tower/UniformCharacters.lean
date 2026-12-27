import Tower.UniformBatch
import Tower.UniformRows

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.SignAction
noncomputable section

variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]

lemma product_agreement {X M : Type} [CommMonoid X] [CommMonoid M]
    (f g : X →* M) {xs : List X} (h : ∀ x ∈ xs, f x = g x) {x : X} (hx : x ∈ products xs) :
    f x = g x := by
  induction xs generalizing x with
  | nil => simp [products] at hx; simp [hx]
  | cons a l ih =>
    have rest : ∀ x ∈ l, f x = g x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases List.mem_append.mp hx with hx | hx
    · exact ih rest hx
    · obtain ⟨z,hz,eq⟩ := List.mem_map.mp hx
      rw [← eq,map_mul,map_mul,h a (by simp),ih rest hz]

lemma old_agreement {a : Side} {ps : List ℕ} (hs : Valid ps)
    (f g : Class a →* Sign) (h : ∀ x ∈ generators a ps, f (image x) = g (image x))
    (y : Old a ps) : f y.val = g y.val :=
  product_agreement f g (fun _ hx => by
    obtain ⟨x,hx',eq⟩ := List.mem_map.mp hx
    rw [← eq]
    exact h x hx') (mem_of_supported hs y.property)

lemma gen_norm_unit {ps : List ℕ} {p : ℕ} {x : O .B}
    (hs : Valid ps) (hp : p.Prime) (fresh : p ∉ ps)
    (hx : x ∈ generators .B ps) : ¬(p:ℤ) ∣ Algebra.norm ℤ x := by
  intro h
  rcases List.mem_append.mp hx with hu | hg
  · exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      (isUnit_of_dvd_unit h ((units_ok _ _ hu).map (Algebra.norm ℤ)))
  obtain ⟨_,q,hq,hd⟩ := prime_entry hs hg
  have pdiv := h.trans (map_dvd (Algebra.norm ℤ) hd)
  have he : Algebra.norm ℤ (q : O .B) = (q : ℤ)^4 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int,Int.cast_pow,Int.cast_natCast]
    change Algebra.norm ℚ (algebraMap (O .B) (K .B) (q : O .B)) = (q:ℚ)^4
    rw [map_natCast,Algebra.norm_natCast,degree .B]
  rw [he, ← Nat.cast_pow,Int.natCast_dvd_natCast] at pdiv
  have qp := rational_prime (hs.subset q hq)
  exact fresh (((Nat.dvd_prime qp).mp (hp.dvd_of_dvd_pow pdiv)).resolve_left hp.ne_one ▸ hq)

lemma divisibility_norm {p : ℕ} {g x : O .B} (hp : p.Prime)
    (hg : Prime g) (hd : g ∣ (p : O .B)) (hx : g ∣ x) :
    (p:ℤ) ∣ Algebra.norm ℤ x := by
  let I := ideal g
  let _ : I.IsMaximal := maximal hg
  let f := Ideal.Quotient.mk I
  let _ := Ideal.Quotient.field I
  have hchar : CharP (O .B ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd))
  have h₀ := (CharP.cast_eq_zero_iff (O .B ⧸ I) p (Ideal.absNorm I)).mp
    (by rw [← map_natCast f]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem I))
  have h₁ : I.absNorm ∣ (Algebra.norm ℤ x).natAbs := by
    simpa only [Ideal.absNorm_span_singleton] using
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).mpr (Ideal.mem_span_singleton.mpr hx))
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (h₀.trans h₁))

namespace PrimeFamily
variable {B : FieldInputs N} (F : PrimeFamily B)

theorem seed_gen (c : Bool) : F.gen (seed c) = initial c := by
  cases c
  · exact F.seedP
  · exact F.seedQ

theorem good_seed (c : Bool) : F.D.good (seed c) := by
  cases c
  · exact F.D.p0.1
  · exact F.D.q0.1

/-- Apply the unit-reduction rule for the completion at the marked
prime. The off-diagonal residue label is from this family's Frobenius. -/
theorem edge_units {p q : ℕ} (hp : F.D.good p) (hq : F.D.good q) (ne : p ≠ q)
    (χ : Class .B →* Sign)
    (residue : ∀ x : O .B, ¬ F.gen q ∣ x →
      χ (image x) = tok (nonsquare (FirstPair.principal (F.gen q)) x)) :
    χ (image (F.gen p)) = tok (F.D.edge p q) := by
  let s := F.split q hq
  have hu : ¬ F.gen q ∣ F.gen p := fun h =>
    coprime (F.D.prime q hq) (F.D.prime p hp) ne.symm s.left s.left_dvd
      (h.trans (F.arithmetic p hp).2.2.1)
  rw [residue _ hu, F.cross_bit p q hp hq ne]

theorem marked_old {ps : List ℕ} (hs : Valid ps) {p : ℕ} (hp : F.D.good p)
    (fresh : ∀ q, F.D.good q → q ∉ ps) (χ χseed : Class .B →* Sign)
    (root : ∀ x ∈ generators .B ps, ∃ r : Seven.Tower.SignAction.O,
      r.val ∈ N ∧ r^2 = value B.incl x)
    (residue : ∀ x : O .B, ¬ F.gen p ∣ x →
      χ (image x) = tok (nonsquare (FirstPair.principal (F.gen p)) x))
    (seed_residue : ∀ x : O .B, ¬ initial (side p) ∣ x →
      χseed (image x) = tok (nonsquare (FirstPair.principal (initial (side p))) x))
    (y : Old .B ps) :
    χ y.val = χseed y.val := by
  apply old_agreement hs χ χseed _ y
  intro x hx
  let q := seed (side p)
  have hq : F.D.good q := F.good_seed _
  have np := gen_norm_unit hs (F.D.prime _ hp) (fresh _ hp) hx
  have nq := gen_norm_unit hs (F.D.prime _ hq) (fresh _ hq) hx
  let s := F.split p hp
  let t := F.split q hq
  have h1 : ¬ F.gen p ∣ x := fun h => np (divisibility_norm (F.D.prime _ hp) s.left s.left_dvd h)
  have h2 : ¬ initial (side p) ∣ x := by
    rw [← F.seed_gen (side p)]
    exact fun h => nq (divisibility_norm (F.D.prime _ hq) t.left t.left_dvd h)
  rw [residue x h1,seed_residue x h2,F.mark_bit p hp x (root x hx) np nq]

theorem norm_gen (p : ℕ) (hp : F.D.good p) : normMap .B (image (F.gen p)) = 1 := by
  have nz : (F.gen p : K .B) ≠ 0 := fun h => (F.split p hp).left.ne_zero (NumberField.RingOfIntegers.ext h)
  change normMap .B (cl (F.gen p : K .B)) = 1
  rw [normMap_cl _ nz,(F.arithmetic p hp).2.1,cl_eq]
  exact ⟨(p:ℚ),by ring⟩

theorem ray_class (p : ℕ) (hp : F.D.good p) (V : LocalSymbol) (hV : V ∈ B.places) :
    sqMap V.emb (image (F.gen p)) = sqMap V.emb (image (a := .B) (initial (side p))) := by
  obtain ⟨t,nt,he⟩ := F.ray p hp V hV
  have h0 : (initial (side p)).val ≠ 0 := by
    rw [← F.seed_gen]
    exact fun h => (F.split _ (F.good_seed _)).left.ne_zero (NumberField.RingOfIntegers.ext h)
  let x : FirstPair.O := F.gen p
  let y : FirstPair.O := initial (side p)
  calc
    _ = cl (V.emb x.val) := sqMap_cl V.emb x.val
    _ = cl (V.emb y.val) := by
      change V.emb x.val = V.emb y.val * t^2 at he
      have hs : cl (t^2) = 1 := (cl_eq _).mpr ⟨t,by ring⟩
      rw [he,cl_mul ((map_ne_zero_iff V.emb V.emb.injective).mpr h0)
        (pow_ne_zero 2 nt),hs,mul_one]
    _ = _ := (sqMap_cl V.emb y.val).symm

theorem paired_cross {n : ℕ} (e : Fin n ↪o ℕ) (χ : Index n → Class .B →* Sign)
    (residue : ∀ i (x : O .B), ¬ F.gen (family F.D e i) ∣ x →
      χ i (image x) = tok (nonsquare (FirstPair.principal (F.gen (family F.D e i))) x)) :
    ∀ i j, j ≠ i → χ i (image (F.gen (family F.D e j))) =
      tok (F.D.edge (family F.D e j) (family F.D e i)) :=
  fun i j ne => F.edge_units (family_ok _ _ j).1 (family_ok _ _ i).1
    ((family_injective _ _).ne ne) (χ i) (residue i)

theorem paired_mark {ps : List ℕ} {n : ℕ} (hs : Valid ps) (e : Fin n ↪o ℕ)
    (bound : ∀ p ∈ ps, p < 797 ∨ p = 85121)
    (root : ∀ x ∈ generators .B ps, ∃ r : Seven.Tower.SignAction.O,
      r.val ∈ N ∧ r^2 = value B.incl x)
    (χ : Index n → Class .B →* Sign) (seedχ : Bool → Class .B →* Sign)
    (residue : ∀ i (x : O .B), ¬ F.gen (family F.D e i) ∣ x →
      χ i (image x) = tok (nonsquare (FirstPair.principal (F.gen (family F.D e i))) x))
    (seed_residue : ∀ c (x : O .B), ¬ initial c ∣ x →
      seedχ c (image x) = tok (nonsquare (FirstPair.principal (initial c)) x)) :
    ∀ i (y : Old .B ps), readBit (χ i y.val) = readBit (seedχ i.2 y.val) := by
  intro i y
  have hc : side (family F.D e i) = i.2 := F.side_eq ▸ (family_ok F.D e i).2
  have he := F.marked_old hs (family_ok F.D e i).1
    (fun p hp => F.old_fresh bound hp (F.prime_large hp))
    (χ i) (seedχ (side (family F.D e i))) root (residue i) (seed_residue _) y
  rw [hc] at he
  exact congrArg readBit he

end PrimeFamily

#print axioms PrimeFamily.edge_units
#print axioms PrimeFamily.marked_old
#print axioms PrimeFamily.ray_class
#print axioms PrimeFamily.paired_cross
#print axioms PrimeFamily.paired_mark
end
end Seven.Tower.Uniform
