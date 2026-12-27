import Tower.PairingGraphs
import Tower.PairingConjugate
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace Seven.Tower.Pairing
open Seven.Mumford Polynomial
open scoped Pointwise
noncomputable section

theorem coprime_over_closure {K : Type*} [Field K] {U W : K[X]}
    (h : ∀ x : AlgebraicClosure K, aeval x U = 0 → aeval x W ≠ 0) : IsCoprime U W := by
  classical
  let := IsBezout.toGCDDomain K[X]
  by_contra hn
  have hG : ¬ IsUnit (gcd U W) := fun hu => hn ((gcd_isUnit_iff U W).mp hu)
  have hdeg : (gcd U W).degree ≠ 0 := fun hz => hG (isUnit_iff_degree_eq_zero.mpr hz)
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root ((gcd U W).map i) (by rwa [degree_map_eq_of_injective i.injective])
  have hx' : aeval x (gcd U W) = 0 := by
    rw [← eval_map_algebraMap]
    exact hx
  exact h x (aeval_eq_zero_of_dvd_aeval_eq_zero (gcd_dvd_left _ _) hx')
    (aeval_eq_zero_of_dvd_aeval_eq_zero (gcd_dvd_right _ _) hx')

private theorem graph_same_ordinate {R : Type*} [CommRing R] {u w g : R}
    (h : IsCoprime u w) : graphIdeal u g * graphIdeal w g = graphIdeal (u*w) g := by
  rw [graphIdeal,graphIdeal,graphIdeal,Ideal.span_mul_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    have h₁ : u*w ∈ Ideal.span ({u*w,g} : Set R) := Ideal.subset_span (by simp)
    have h₂ : g ∈ Ideal.span ({u*w,g} : Set R) := Ideal.subset_span (by simp)
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact h₁
    · exact Ideal.mul_mem_left _ _ h₂
    · exact Ideal.mul_mem_right _ _ h₂
    · exact Ideal.mul_mem_left _ _ h₂
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with hx|hx
    · subst x
      exact Ideal.subset_span (Set.mem_mul.mpr ⟨u,by simp,w,by simp,rfl⟩)
    · subst x
      obtain ⟨a,b,hab⟩ := h
      have hu : u*g ∈ Ideal.span (({u,g} : Set R)*{w,g}) :=
        Ideal.subset_span (Set.mem_mul.mpr ⟨u,by simp,g,by simp,rfl⟩)
      have hw : w*g ∈ Ideal.span (({u,g} : Set R)*{w,g}) :=
        Ideal.subset_span (Set.mem_mul.mpr ⟨g,by simp,w,by simp,mul_comm _ _⟩)
      have hmem := Ideal.add_mem _ (Ideal.mul_mem_left _ a hu) (Ideal.mul_mem_left _ b hw)
      have eq : a*(u*g)+b*(w*g)=g := by linear_combination g*hab
      rwa [eq] at hmem

variable {K : Type*} [Field K]

/-- Multiply through by the opposite abscissa to obtain the principal
relation for a conjugate-factor trivializer. The third graph on the right
has the opposite ordinate and is the conjugated local divisor. -/
theorem conjugate_factor_relation {d : K} {U W Wbar H : K[X]} (c : Kˣ)
    (h : neighborPolynomial d - H^2 = C (c : K)*U*(W*Wbar))
    (hU : IsCoprime U (W*Wbar)) (hW : IsCoprime W Wbar)
    (hH : IsCoprime Wbar (2*H)) :
    curveGraph d U H * curveGraph d W H * Ideal.span {coordC d Wbar} =
      Ideal.span {coordY d - coordC d H} * curveGraph d Wbar (-H) := by
  let i := coordC d
  let Y := coordY d
  let g := Y-i H
  let k := Y+i H
  have he : g*k = i (C (c : K))*(i U*(i W*i Wbar)) := by
    have he' : g*k = i (neighborPolynomial d-H^2) := by
      rw [map_sub,map_pow]
      change (Y-i H)*(Y+i H) = i (neighborPolynomial d)-(i H)^2
      rw [← coordY_sq]
      change (Y-i H)*(Y+i H) = Y^2-(i H)^2
      ring
    rw [he',h,map_mul,map_mul,map_mul,mul_assoc]
  let u := c.map (i.comp C).toMonoidHom
  have hi : (↑(u⁻¹) : Neighbor d) * i (C (c : K)) = 1 := u.inv_val
  have hg : g ∣ i U*(i W*i Wbar) := by
    refine ⟨↑(u⁻¹)*k,?_⟩
    calc
      _ = (↑(u⁻¹) : Neighbor d)*(i (C (c : K))*(i U*(i W*i Wbar))) := by
        rw [← mul_assoc (↑(u⁻¹) : Neighbor d) (i (C (c : K))),hi,one_mul]
      _ = g*(↑(u⁻¹)*k) := by rw [← he]; ring
  have hprincipal : curveGraph d U H * (curveGraph d W H * curveGraph d Wbar H) =
      Ideal.span {g} := by
    change graphIdeal (i U) g * (graphIdeal (i W) g * graphIdeal (i Wbar) g) = _
    rw [graph_same_ordinate (hW.map i)]
    apply graph_product _ _ _ hg
    rw [← map_mul]
    exact hU.map i
  have hOpp : curveGraph d Wbar H * curveGraph d Wbar (-H) = Ideal.span {i Wbar} := by
    apply curveGraph_opposite d Wbar H _ hH
    rw [h]
    exact ⟨C (c:K)*U*W,by ring⟩
  rw [← hOpp,← mul_assoc,mul_assoc (curveGraph d U H),hprincipal]

/-- The exceptional quartics can be checked by testing their roots in a
geometric fibre. In particular a common root of the two factors would
annul the derivative of their product. -/
theorem conjugate_factor_from_support {d : K} {U W Wbar H G : K[X]} (c : Kˣ)
    (h : neighborPolynomial d - H^2 = C (c : K)*U*G) (hG : W*Wbar = G)
    (hs : ∀ x : AlgebraicClosure K, aeval x G = 0 →
      aeval x U ≠ 0 ∧ aeval x (2*H) ≠ 0 ∧ aeval x (derivative G) ≠ 0) :
    curveGraph d U H * curveGraph d W H * Ideal.span {coordC d Wbar} =
      Ideal.span {coordY d - coordC d H} * curveGraph d Wbar (-H) := by
  apply conjugate_factor_relation c (hG.symm ▸ h)
  · apply IsCoprime.symm
    rw [hG]
    exact coprime_over_closure (fun x hx => (hs x hx).1)
  · apply coprime_over_closure
    intro x hx hy
    have hz : aeval x G = 0 := by rw [← hG,map_mul,hx,zero_mul]
    apply (hs x hz).2.2
    rw [← hG,derivative_mul,map_add,map_mul,map_mul,hx,hy,zero_mul,mul_zero,zero_add]
  · apply coprime_over_closure
    intro x hx
    have hroot : aeval x G = 0 := by rw [← hG,map_mul,hx,mul_zero]
    exact (hs x hroot).2.1

#print axioms conjugate_factor_relation
#print axioms conjugate_factor_from_support
end
end Seven.Tower.Pairing
