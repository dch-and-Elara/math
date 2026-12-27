import Tower.DetectTarget

namespace Seven.Tower.Detection
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive
open Seven.Characters Seven.Tower.LocalGlobal Seven.Tower.Primes Seven.Tower.Primes.Data
open Seven.Tower.Norm
noncomputable section
variable {F : Data} {n : ℕ} {e : EmbeddingQ}
  {A T G : Type} [AddCommGroup A] [AddCommGroup T] [AddCommGroup G]
  {S : Cube n → Type} [∀ i, AddCommGroup (S i)]

/-- Root coordinate in the archive agrees with the quartic generator of §5. -/
theorem root_match (F : Data) (n : ℕ) (e : EmbeddingQ) :
    F.embed n e (Global.theta .J) = F.alpha n (modelPoint e) := by
  have q : Global.theta .J = 16*(root .J)^3 - 36*(root .J)^2 - 40*root .J + 73 := by
    decide +kernel
  apply Subtype.ext
  rw [embed_apply,q]
  change _ = Primes.Data.theta (modelPoint e)
  simp [Primes.Data.theta,modelPoint,map_ofNat]

/-- Rational Kummer sequence, identification of the source component, and
functoriality on all H¹ classes under a split quadratic twist. The branch
coordinate is scaled by the square of the chosen splitting element. -/
structure Leaf (R : Target F n e A T G) (D : Components S T) (a : Cube n) (r : Run) where
  H : Type
  W : Type
  L : PlaceQ → Type*
  [gH : AddCommGroup H]
  [gW : AddCommGroup W]
  [gL : ∀ v, AddCommGroup (L v)]
  loc : ∀ v, W →+ L v
  δ : H →+ W
  maps : DescentMaps loc δ r
  range2 : ∀ x, x ∈ δ.range ↔ (2:ℕ) • x = 0
  ident : primary loc ≃+ S a
  baseChange : W →+ G
  compat : ∀ x : primary loc, R.j (D.res a (ident x)) = baseChange x.val
  natural : ∀ (u : F.K n), u ≠ 0 → u^2 = algebraMap ℚ (F.K n) (r.twist : ℚ) →
    ∀ f : K r.side →+* F.At n e,
    f ((r.twist : K r.side) * Global.theta r.side) =
      (algebraMap (F.K n) (F.At n e) u)^2 * F.alpha n (modelPoint e) →
    ∀ x : H, baseChange (δ x) = R.δ (Additive.ofMul (sqMap f (toClass maps x)))

attribute [instance] Leaf.gH Leaf.gW Leaf.gL

namespace Leaf
variable {R : Target F n e A T G} {D : Components S T} {a : Cube n} {r : Run}

theorem send (B : Leaf R D a r) (avoid : ¬ F.good 85121) (tw : F.twist a = r.twist)
    (f : K r.side →+* F.At n e) (hf : f (Global.theta r.side) = F.alpha n (modelPoint e))
    {t : K r.side} (hx : ∃ x : selmer B.loc B.δ, toClass B.maps x.val = cl t) :
    ∃ y : S a, (2:ℕ) • y = 0 ∧ R.j (D.res a y) = R.δ (Additive.ofMul (sqMap f (cl t))) := by
  obtain ⟨x,hx⟩ := hx
  let y := restrict B.loc B.δ B.range2 x
  refine ⟨B.ident y.val,by rw [← map_nsmul,show (2:ℕ) • y.val = 0 from y.property,map_zero],?_⟩
  have hu := F.gen_sq a
  rw [tw] at hu
  have he : f ((r.twist : K r.side) * Global.theta r.side) =
      (algebraMap (F.K n) (F.At n e) (F.generator a))^2 * F.alpha n (modelPoint e) := by
    rw [map_mul,map_intCast,hf,← map_pow,hu,map_intCast,map_intCast]
  rw [B.compat,← hx]
  exact B.natural _ (F.gen_nonzero avoid a) hu f he x.val

end Leaf

theorem twists (F : Data) (m : ℕ) :
    F.twist (headChar m 1 0) = J1.twist ∧ F.twist (headChar m 0 1) = J2.twist ∧
      F.twist (headChar m 1 1) = J3.twist := by
  change _ = ((-79:ℤ):ℚ) ∧ _ = ((-1617299:ℤ):ℚ) ∧ _ = ((127766621:ℤ):ℚ)
  norm_num [Primes.Data.twist,Fin.prod_univ_succ,headChar,radicand]

end
#print axioms Leaf.send
#print axioms twists
end Seven.Tower.Detection
