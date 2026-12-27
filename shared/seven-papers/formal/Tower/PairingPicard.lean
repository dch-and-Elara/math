import Tower.PairingOrders
import Tower.AffinePicard
import Mathlib.RingTheory.FractionalIdeal.Inverse

/-! Principal-divisor relations on the affine coordinate ring of the
Richelot neighbour. The graph ideals represent the finite effective
divisors, using the rational point at infinity as base point. -/
namespace Seven.Tower.Pairing
open Polynomial
noncomputable section

section Ideal
variable {R : Type*} [CommRing R]

def graphIdeal (u g : R) : Ideal R := Ideal.span ({u,g} : Set R)

private theorem mem_left (u g : R) : u ∈ graphIdeal u g := Ideal.subset_span (Set.mem_insert _ _)
private theorem mem_right (u g : R) : g ∈ graphIdeal u g :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

private theorem graph_le {u g : R} {I : Ideal R} (hu : u ∈ I) (hg : g ∈ I) :
    graphIdeal u g ≤ I := by
  apply Ideal.span_le.mpr
  intro z hz
  rcases (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hz : z=u ∨ z=g) with rfl|rfl
  · exact hu
  · exact hg

private theorem product_le {u g w k : R} {I : Ideal R}
    (huw : u*w ∈ I) (huk : u*k ∈ I) (hgw : g*w ∈ I) (hgk : g*k ∈ I) :
    graphIdeal u g * graphIdeal w k ≤ I := by
  rw [graphIdeal,graphIdeal,Ideal.span_mul_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> assumption

/-- One copy of each conjugate graph has divisor cut out by the abscissa
polynomial. The condition coprime u (k−g) rules out a branch point. -/
theorem graph_opposite (u g k : R) (hd : u ∣ g*k) (hcop : IsCoprime u (k-g)) :
    graphIdeal u g * graphIdeal u k = Ideal.span {u} := by
  let I := graphIdeal u g * graphIdeal u k
  have h₁ : u*u ∈ I := Ideal.mul_mem_mul (mem_left u g) (mem_left u k)
  have h₂ : u*k ∈ I := Ideal.mul_mem_mul (mem_left u g) (mem_right u k)
  have h₃ : u*g ∈ I := by
    rw [mul_comm]; exact Ideal.mul_mem_mul (mem_right u g) (mem_left u k)
  have hu := Ideal.sub_mem I h₂ h₃
  rw [← mul_sub] at hu
  obtain ⟨a,b,hab⟩ := hcop
  have h4 : u ∈ I := by
    have h := Ideal.add_mem I (Ideal.mul_mem_left I a h₁) (Ideal.mul_mem_left I b hu)
    have he : a*(u*u)+b*(u*(k-g)) = u := by linear_combination u*hab
    rwa [he] at h
  exact le_antisymm (product_le
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _))
    (Ideal.mem_span_singleton.mpr hd)) ((Ideal.span_singleton_le_iff_mem I).mpr h4)

/-- Tangency of multiplicity two gives the square of the graph ideal. -/
theorem graph_square (w g k : R) (hd : w^2 ∣ g*k) (hcop : IsCoprime w (k-g)) :
    graphIdeal w g ^ 2 = graphIdeal (w^2) g := by
  simp only [pow_two]
  let I := graphIdeal w g * graphIdeal w g
  have hw2 : w*w ∈ I := Ideal.mul_mem_mul (mem_left w g) (mem_left w g)
  have hwg : w*g ∈ I := Ideal.mul_mem_mul (mem_left w g) (mem_right w g)
  have hgg : g*g ∈ I := Ideal.mul_mem_mul (mem_right w g) (mem_right w g)
  obtain ⟨q,hq⟩ := hd
  rw [pow_two] at hq
  have hgk : g*k ∈ I := by rw [hq,mul_comm]; exact Ideal.mul_mem_left I _ hw2
  have hsub := Ideal.sub_mem I hgk hgg
  rw [← mul_sub,mul_comm] at hsub
  obtain ⟨a,b,hab⟩ := hcop
  have hg : g ∈ I := by
    have hh := Ideal.add_mem I (Ideal.mul_mem_left I a hwg) (Ideal.mul_mem_left I b hsub)
    have he : a*(w*g)+b*((k-g)*g) = g := by linear_combination g*hab
    rwa [he] at hh
  apply le_antisymm _ (graph_le hw2 hg)
  refine product_le (mem_left _ _) (Ideal.mul_mem_left _ _ (mem_right _ _)) ?_
    (Ideal.mul_mem_left _ _ (mem_right _ _))
  exact (mul_comm w g) ▸ Ideal.mul_mem_left _ w (mem_right _ g)

/-- Distinct abscissa supports partition a principal divisor on a graph. -/
theorem graph_product (u w g : R) (hd : g ∣ u*w) (hcop : IsCoprime u w) :
    graphIdeal u g * graphIdeal w g = Ideal.span {g} := by
  let I := graphIdeal u g * graphIdeal w g
  have hu : u*g ∈ I := Ideal.mul_mem_mul (mem_left u g) (mem_right w g)
  have hw : w*g ∈ I := by
    rw [mul_comm]; exact Ideal.mul_mem_mul (mem_right u g) (mem_left w g)
  obtain ⟨a,b,hab⟩ := hcop
  have hg : g ∈ I := by
    have hh := Ideal.add_mem I (Ideal.mul_mem_left I a hu) (Ideal.mul_mem_left I b hw)
    have he : a*(u*g)+b*(w*g) = g := by linear_combination g*hab
    rwa [he] at hh
  exact le_antisymm (product_le
    (Ideal.mem_span_singleton.mpr hd)
    (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _))
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
    ((Ideal.span_singleton_le_iff_mem I).mpr hg)

/-- The principal relation for a genuine half, as an equality of integral ideals. -/
theorem graph_half_ideal (u w g k : R) (hd : g ∣ u*w^2) (h₁ : IsCoprime u w)
    (h₂ : IsCoprime w (k-g)) (h₃ : w^2 ∣ g*k) :
    graphIdeal u g * graphIdeal w g ^ 2 = Ideal.span {g} := by
  rw [graph_square _ _ _ h₃ h₂]
  exact graph_product _ _ _ hd h₁.pow_right

end Ideal

section Coordinate
variable {K : Type*} [Field K]

def neighborPolynomial (d : K) : K[X] :=
  C d * (X * (X^4 - 60*X^3 + 798*X^2 - 3852*X + 297))

abbrev Neighbor (d : K) := QuadraticAlgebra K[X] (neighborPolynomial d) 0

theorem neighbor_degree (d : K) (hd : d ≠ 0) : (neighborPolynomial d).natDegree = 5 := by
  unfold neighborPolynomial
  rw [natDegree_C_mul hd]
  compute_degree!

instance neighborDomain (d : K) [NeZero d] : IsDomain (Neighbor d) := by
  have hf : neighborPolynomial d ≠ 0 := by
    intro hz
    have h := neighbor_degree d (NeZero.ne d)
    rw [hz,natDegree_zero] at h
    contradiction
  have norm_zero (z : Neighbor d) (h : z.norm = 0) : z = 0 := by
    have he : z.re^2 = neighborPolynomial d * z.im^2 := by
      simpa [QuadraticAlgebra.norm_def,pow_two,mul_assoc] using sub_eq_zero.mp h
    by_cases hi : z.im = 0
    · rw [hi,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
      exact QuadraticAlgebra.ext (by by_contra hn; exact pow_ne_zero 2 hn he) hi
    have eq := congrArg Polynomial.natDegree he
    rw [natDegree_mul hf (pow_ne_zero _ hi),natDegree_pow,natDegree_pow,
      neighbor_degree d (NeZero.ne d)] at eq
    omega
  have : NoZeroDivisors (Neighbor d) := by
    constructor
    intro x y h
    have hn := congrArg QuadraticAlgebra.norm h
    rw [map_mul,QuadraticAlgebra.norm_zero,mul_eq_zero] at hn
    exact hn.imp (norm_zero _) (norm_zero _)
  exact IsDomain.mk

def coordC (d : K) : K[X] →+* Neighbor d := algebraMap _ _

def coordY (d : K) : Neighbor d := QuadraticAlgebra.omega

theorem coordY_sq (d : K) : coordY d ^ 2 = coordC d (neighborPolynomial d) := by
  rw [coordY,pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp [coordC]

def curveGraph (d : K) (U H : K[X]) : Ideal (Neighbor d) :=
  graphIdeal (coordC d U) (coordY d - coordC d H)

/-- On this actual affine model the two conjugate graph ideals have
principal product. -/
theorem curveGraph_opposite (d : K) (U H : K[X])
    (hd : U ∣ neighborPolynomial d-H^2) (hcop : IsCoprime U (2*H)) :
    curveGraph d U H * curveGraph d U (-H) = Ideal.span {coordC d U} := by
  unfold curveGraph
  rw [map_neg,sub_neg_eq_add]
  apply graph_opposite
  · have he : (coordY d-coordC d H)*(coordY d+coordC d H) =
        coordC d (neighborPolynomial d-H^2) := by
      rw [map_sub,map_pow,← coordY_sq]
      ring
    rw [he]
    exact map_dvd (coordC d) hd
  · convert hcop.map (coordC d) using 1
    simp only [map_mul,map_ofNat]
    ring

/-- The tangency relation becomes principal in the explicit ring.
The source and half abscissas and the half ordinate are coprime as in
the support certificates. -/
theorem curveGraph_half (d : K) (U W H : K[X]) (c : Kˣ)
    (h : neighborPolynomial d - H^2 = Polynomial.C (c : K)*U*W^2)
    (hUW : IsCoprime U W) (hWH : IsCoprime W (2*H)) :
    curveGraph d U H * curveGraph d W H ^ 2 =
      Ideal.span {coordY d-coordC d H} := by
  let Y := coordY d
  let i := coordC d
  have hn : (Y-i H)*(Y+i H) = i (neighborPolynomial d-H^2) := by
    rw [map_sub,map_pow,← coordY_sq]
    change (Y-i H)*(Y+i H) = Y^2-(i H)^2
    ring
  let unit := c.map (i.comp Polynomial.C).toMonoidHom
  have hui : (↑(unit⁻¹) : Neighbor d) * i (Polynomial.C (c : K)) = 1 :=
    unit.inv_val
  have he : (Y-i H)*(Y+i H) = i (Polynomial.C (c : K))*(i U*(i W)^2) := by
    rw [hn,h,map_mul,map_mul,map_pow,mul_assoc]
  unfold curveGraph
  apply graph_half_ideal _ _ _ (Y+i H)
  · refine ⟨unit⁻¹ * (Y+i H),?_⟩
    change i U * (i W)^2 = _
    have eq := congrArg (fun x => (↑(unit⁻¹) : Neighbor d)*x) he
    change (↑(unit⁻¹) : Neighbor d)*((Y-i H)*(Y+i H)) =
      (↑(unit⁻¹) : Neighbor d)*(i (Polynomial.C (c : K))*(i U*(i W)^2)) at eq
    rw [← mul_assoc (↑(unit⁻¹) : Neighbor d) (i (Polynomial.C (c : K))),
      hui,one_mul] at eq
    change i U * (i W)^2 = (Y-i H)*(↑(unit⁻¹)*(Y+i H))
    linear_combination -eq
  · exact hUW.map i
  · convert hWH.map i using 1
    simp only [map_mul,map_ofNat]
    ring
  · change (i W)^2 ∣ (Y-i H)*(Y+i H)
    rw [he,← mul_assoc]
    exact dvd_mul_left _ _

end Coordinate

#print axioms graph_half_ideal
#print axioms neighborDomain
#print axioms curveGraph_half
#print axioms curveGraph_opposite
end
end Seven.Tower.Pairing
