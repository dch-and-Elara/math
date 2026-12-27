import Tower.AllProper
import Tower.SixHits
import Tower.Conclusion

namespace Seven.Tower.Norm
open Primes Primes.Data Seven.Characters Seven.Radicals Height
noncomputable section

variable {F : Data} {X Y : ℕ → ℚ → Type} [∀ n d, AddCommGroup (X n d)]
  [∀ n d, AddCommGroup (Y n d)] {m : ℕ} (H : Family F X Y m)
  {S : Sites} (C : Coeff S) (χ : S.G → Cube (m+2))

/-- Realization of the rational and top two-primary groups in cohomology.
The local comparison at the intermediate fields is in Family. -/
structure Comparison (F : Data) (X : ℕ → ℚ → Type) [∀ n d, AddCommGroup (X n d)]
    {m : ℕ} {S : Sites} (C : Coeff S) (χ : S.G → Cube (m+2)) where
  line : ∀ a, X 0 (F.twist a) ≃+ (C.line χ a).Classes
  top : X (m+2) 1 ≃+ (C.weil χ).Classes

def Outcome (F : Data) (Y : ℕ → ℚ → Type) [∀ n d, AddCommGroup (Y n d)]
    {m : ℕ} {S : Sites} (C : Coeff S) (χ : S.G → Cube (m+2)) : Prop :=
  Module.finrank ℚ (F.K (m+2)) = 2^(m+2) ∧ Module.rank ℤ (Y (m+2) 1) = 0 ∧
  Nat.card (C.weil χ).Classes = 2^((8*(m+2)-6)*2^m+8) ∧
  (∀ t : (C.weil χ).Classes, (2^(m+4) : ℕ) • t = 0) ∧
  Nonempty ((nsmulAddMonoidHom (α := (C.weil χ).Classes) (2^(m+3))).range ≃+
    (Height.Bit × Height.Bit)) ∧
  (∃ t : (C.weil χ).Classes, addOrderOf t = 2^(m+4) ∧ t ∉ C.old χ)

include H in
theorem Family.cohomological (avoid : ¬ F.good 85121) (sg : ∀ p, F.good p → Signs p)
    (B : Comparison F X C χ) (P : PairData (C.components χ))
    (labels : V →+ (C.weil χ).Classes) (R : SixHits (C.components χ) labels)
    (z : L) (hz : originalModel z = 0) (det : F.Detect (m+2) z labels) :
    Outcome F Y C χ := by
  have J := H.inputs avoid (signs_of_good F sg m)
  have planes (a : Cube (m+2)) (h : special a) :
      Nonempty (Height.Plane ≃+ (C.line χ a).Classes) := by
    obtain ⟨b⟩ := (J.character F a).shape.1 h
    exact ⟨b.trans (B.line a)⟩
  have rest (a : Cube (m+2)) (h : ¬special a) (x : (C.line χ a).Classes) :
      (2:ℕ) • x = 0 := by
    obtain ⟨y,rfl⟩ := (B.line a).surjective x
    rw [← map_nsmul,J.rest a h,map_zero]
  have four (a : Cube (m+2)) (x : (C.line χ a).Classes) : (4:ℕ) • x = 0 := by
    obtain ⟨y,rfl⟩ := (B.line a).surjective x
    rw [← map_nsmul,(J.character F a).four,map_zero]
  obtain ⟨E⟩ := R.lift P (F.detect_injective avoid _ z hz labels det) planes rest
  obtain ⟨points,_,card⟩ := H.top avoid sg
  exact ⟨(F.tower avoid).2.1 _,Module.rank_eq_zero_iff_isTorsion.mpr
    (isAddTorsion_iff_isTorsion_int.mp (fun _ => isOfFinAddOrder_of_finite _)),
    (Nat.card_congr B.top.toEquiv).symm.trans card,Height.killed E,
    ⟨Height.topEquiv E⟩,C.primitive χ four E⟩

end
#print axioms Family.cohomological
end Seven.Tower.Norm
