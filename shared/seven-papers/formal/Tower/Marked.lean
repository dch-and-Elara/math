import Tower.PositiveNorm
import Descent.GlobalClass
namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField Seven.Tower.Primes.Data IsDedekindDomain
noncomputable section
variable {N : IntermediateField ℚ L} [FiniteDimensional ℚ N]
local instance : NumberField N := NumberField.of_module_finite ℚ N
namespace Fixed
variable (T : Fixed N)

def embed (x : 𝓞 K) : 𝓞 N :=
  ⟨⟨T.incl x.val,T.inside _⟩,(isIntegral_algHom_iff (N.val.restrictScalars ℤ) N.val.injective).mp
    (inject_integral T.incl x.property)⟩

def hom : 𝓞 K →+* 𝓞 N where
  toFun := T.embed
  map_zero' := Subtype.ext (Subtype.ext (map_zero T.incl))
  map_one' := Subtype.ext (Subtype.ext (map_one T.incl))
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add T.incl _ _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul T.incl _ _))

/-- A degree two prime in the quartic with an unramified prime above it. -/
structure Marked (p : ℕ) where
  v : HeightOneSpectrum (𝓞 N)
  over : (p:𝓞 N) ∈ v.asIdeal
  unram : (p:𝓞 N) ∉ v.asIdeal^2
  degree : Ideal.absNorm (v.asIdeal.comap T.hom) = p^2

namespace Marked
variable {T} {p : ℕ} (M : Marked T p)
def below : Ideal (𝓞 K) := M.v.asIdeal.comap T.hom

theorem generator : ∃ a : 𝓞 K, M.below = principal a := by
  have : IsPrincipalIdealRing (𝓞 K) := Seven.Descent.Global.pid .B
  exact ⟨Submodule.IsPrincipal.generator M.below,(Ideal.span_singleton_generator M.below).symm⟩

theorem realize (hp : p.Prime) {a : 𝓞 K} (h : M.below = principal a) :
    Algebra.norm ℚ a.val = (p:ℚ)^2 ∧ ∃ v : Above N p, v.ord (T.incl a.val) = 1 := by
  have habs : Ideal.absNorm M.below = p^2 := M.degree
  rw [h,principal,Ideal.absNorm_span_singleton] at habs
  have over : (p:𝓞 K) ∈ M.below := by rw [below,Ideal.mem_comap,map_natCast];exact M.over
  have hmem : a ∈ M.below := by rw [h]; exact Ideal.subset_span (Set.mem_singleton _)
  rw [h,principal,Ideal.mem_span_singleton] at over
  have hd := map_dvd T.hom over
  rw [map_natCast] at hd
  exact ⟨positive_norm a p hp.pos habs,primeAbove M.v p hp M.over M.unram,
    first_power M.v hp M.over M.unram (T.hom a) hmem hd⟩

end Marked
end Fixed

#print axioms Fixed.Marked.generator
#print axioms Fixed.Marked.realize
end
end Seven.Tower.SignAction
