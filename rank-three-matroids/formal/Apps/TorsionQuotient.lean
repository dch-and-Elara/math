import Apps.Ambient

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [AddCommGroup G]

/-- Taking the period quotient of a nonempty finite basis sumset preserves
the absence of nonzero elements killed by multiplication by `n`. -/
theorem noTorsion_period_quotient [Finite E] (M : Matroid E) (W : E → Set G)
    (hv : Valid W) (hf : ∀ e, (W e).Finite) {n : ℕ} (ht : NoNTorsion n G) :
    NoNTorsion n (G ⧸ periods (sums M W)) := by
  let H := periods (sums M W)
  let : Finite H := finite_periods (sums_finite_of_lists M W hf) (sums_nonempty M W hv)
  have hinj : Function.Injective (fun x : G => n • x) := by
    intro x y h
    change n • x = n • y at h
    apply sub_eq_zero.mp
    apply ht
    rw [nsmul_sub, h, sub_self]
  have hsurj : Function.Surjective (fun x : H => n • x) :=
    Finite.surjective_of_injective (fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h)))
  change NoNTorsion n (G ⧸ H)
  intro a ha
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H a
  have hx : n • x ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff (N := H) (n • x)).mp
    change QuotientAddGroup.mk' H (n • x) = 0
    rw [map_nsmul]
    exact ha
  obtain ⟨y, hy⟩ := hsurj ⟨n • x, hx⟩
  have he : (y : G) = x := hinj (congrArg Subtype.val hy)
  exact (QuotientAddGroup.eq_zero_iff (N := H) x).mpr (he ▸ y.property)

end SS3
