import Tower.PairingOutside
import Tower.GeometricPoints
import Tower.PairingSigned

namespace Seven.Tower.Pairing
open RationalSites Primes.Data
noncomputable section
open scoped Classical

theorem quadratic_root_sign (d : ℚ) (g : Absolute) :
    g (root d) = if character d g then -root d else root d := by
  have h : (g (root d))^2 = (root d)^2 := by rw [← map_pow,sq,g.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · simp [character,h]
  · by_cases e : g (root d) = root d
    · simp [character,e]
    · simp [character,h]

theorem quadratic_character_lc (d : ℚ) : IsLocallyConstant (character d) := by
  let F := IntermediateField.adjoin ℚ ({root d} : Set L)
  let N := IntermediateField.normalClosure ℚ F L
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (root d))
  let : FiniteDimensional ℚ N := normalClosure.is_finiteDimensional ℚ F L
  let : Normal ℚ N := normalClosure.normal ℚ F L
  have hx : root d ∈ N := F.le_normalClosure (IntermediateField.subset_adjoin ℚ _ (by simp))
  let z : N := ⟨root d,hx⟩
  have he : character d = (fun τ : Gal(N/ℚ) => decide (τ z ≠ z)) ∘ fun σ : Absolute => σ.restrictNormal N := by
    funext σ
    have h : σ.restrictNormal N z = z ↔ σ (root d) = root d := by
      have hf := AlgEquiv.restrictNormal_apply N σ z
      exact ⟨fun h => hf.symm.trans (congrArg Subtype.val h), fun h => Subtype.ext (hf.trans h)⟩
    simp [character,h]
  rw [he]
  intro U
  exact (InfiniteGalois.restrictNormalHom_continuous N).isOpen_preimage
    ((fun τ : Gal(N/ℚ) => decide (τ z ≠ z)) ⁻¹' U) (isOpen_discrete _)

theorem local_square_character (v : Place) (d : ℚ) (hd : IsSquare (algebraMap ℚ (completion v) d))
    (σ : rational.Gv v) : character d (rational.res v σ) = false := by
  let e := Jacobian.incl v (root d)
  have he : e^2 = algebraMap (completion v) (Jacobian.Lᵥ v) (algebraMap ℚ (completion v) d) := by
    change (Jacobian.incl v (root d))^2 = _
    rw [← map_pow,sq,AlgHom.commutes,IsScalarTower.algebraMap_apply ℚ (completion v) (Jacobian.Lᵥ v)]
  have h := split_root_fixed he hd (Jacobian.gal v σ)
  have h' : (rational.res v σ : Absolute) (root d) = root d :=
    (Jacobian.incl v).injective ((Jacobian.commutes v σ (root d)).trans h)
  simp [character,h']

namespace PairSeed

def bits (s : PairSeed) (g : Absolute) : Bits := (character s.a g,character s.b g)

theorem bits_mul (s : PairSeed) (g h : Absolute) : s.bits (g*h) = xor (s.bits g) (s.bits h) := by
  exact Prod.ext (character_mul s.a g h) (character_mul s.b g h)

theorem bits_lc (s : PairSeed) : IsLocallyConstant s.bits :=
  (quadratic_character_lc s.a).prodMk (quadratic_character_lc s.b)

theorem finite_split_bits (s : PairSeed) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ s.splitPrimes) (g : rational.Gv (some ⟨p,Fact.out⟩)) :
    (s.bits (rational.res _ g)).1 = false ∨ (s.bits (rational.res _ g)).2 = false := by
  rcases s.split_at hp with h|h
  · exact Or.inl (local_square_character (some ⟨p,Fact.out⟩) s.a h g)
  · exact Or.inr (local_square_character (some ⟨p,Fact.out⟩) s.b h g)

theorem finite_split_uniform (s : PairSeed) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ s.splitPrimes) :
    (∀ g : rational.Gv (some ⟨p,Fact.out⟩), (s.bits (rational.res _ g)).1 = false) ∨
    (∀ g : rational.Gv (some ⟨p,Fact.out⟩), (s.bits (rational.res _ g)).2 = false) := by
  rcases s.split_at hp with h|h
  · exact Or.inl (local_square_character (some ⟨p,Fact.out⟩) s.a h)
  · exact Or.inr (local_square_character (some ⟨p,Fact.out⟩) s.b h)

theorem real_split_bits (s : PairSeed) (h : s = .minus79 ∨ s = .common85121)
    (g : rational.Gv none) : (s.bits (rational.res none g)).1 = false := by
  apply local_square_character none
  change IsSquare (algebraMap ℚ ℝ s.a)
  rcases h with rfl|rfl
  · simpa only [a,map_div₀,map_one,map_ofNat] using split_real_characters.1
  · simpa only [a,map_ofNat] using split_real_characters.2

theorem product_root_sign (s : PairSeed) (g : Absolute) :
    g (root s.a * root s.b) = if swaps (s.bits g) then -(root s.a * root s.b) else root s.a * root s.b := by
  rw [map_mul,quadratic_root_sign,quadratic_root_sign]
  cases ha : character s.a g <;> cases hb : character s.b g <;> simp [bits,swaps,ha,hb]

theorem outside_characters (s : PairSeed) {p : ℕ} [hp : Fact p.Prime] (ho : ¬p ∣ s.supportProduct) :
    let v : Place := some ⟨p,hp.out⟩
    (∀ g : rational.Gv v, (s.bits (rational.res v g)).1 = false) ∨
    (∀ g : rational.Gv v, (s.bits (rational.res v g)).2 = false) ∨
    (∀ g : rational.Gv v, (s.bits (rational.res v g)).1 = (s.bits (rational.res v g)).2) := by
  let v : Place := some ⟨p,hp.out⟩
  obtain ⟨_,⟨a,ha⟩,⟨b,hb⟩,_⟩ := s.outside_units ho
  rcases units_split_or_product_square p (s.outside_odd ho) a b with h|h|h
  · exact Or.inl (local_square_character v s.a (ha ▸ h))
  · exact Or.inr (Or.inl (local_square_character v s.b (hb ▸ h)))
  · rw [ha,hb,← map_mul] at h
    refine Or.inr (Or.inr (fun g => ?_))
    let e : L := root s.a * root s.b
    have he : (Jacobian.incl v e)^2 =
        algebraMap (completion v) (Jacobian.Lᵥ v) (algebraMap ℚ (completion v) (s.a*s.b)) := by
      rw [← map_pow,show e^2 = algebraMap ℚ L (s.a*s.b) by simp [e,mul_pow,sq,map_mul],
        AlgHom.commutes,IsScalarTower.algebraMap_apply ℚ (completion v) (Jacobian.Lᵥ v)]
    have hfix := split_root_fixed he h (Jacobian.gal v g)
    have h₁ : (rational.res v g : Absolute) e = e := (Jacobian.incl v).injective
      ((Jacobian.commutes v g e).trans hfix)
    have h₂ := s.product_root_sign (rational.res v g)
    change _ = (if swaps (s.bits (rational.res v g)) then -e else e) at h₂
    have hn : e ≠ 0 := by
      apply mul_ne_zero
      · intro hz
        exact (map_ne_zero (algebraMap ℚ L)).mpr s.a_ne
          ((RationalSites.sq s.a).symm.trans (by simp [hz]))
      · intro hz
        exact (map_ne_zero (algebraMap ℚ L)).mpr s.b_ne
          ((RationalSites.sq s.b).symm.trans (by simp [hz]))
    rw [h₁] at h₂
    have hnot : swaps (s.bits (rational.res v g)) = false := by
      cases hswap : swaps (s.bits (rational.res v g))
      · rfl
      · simp only [hswap,ite_true] at h₂
        exact (hn (by linear_combination h₂ / 2)).elim
    have agree (t : Bits) : swaps t = false → t.1 = t.2 := by
      obtain ⟨u,w⟩ := t
      cases u <;> cases w <;> decide
    exact agree _ hnot

#print axioms bits_lc
#print axioms finite_split_bits
#print axioms real_split_bits
#print axioms product_root_sign
#print axioms outside_characters
end PairSeed
end
end Seven.Tower.Pairing
