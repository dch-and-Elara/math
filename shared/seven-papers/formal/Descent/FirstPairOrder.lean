import Descent.FirstPairWitness

namespace Seven.Descent.FirstPair

noncomputable section

/-- Exact order one at a nonzero principal prime. -/
def Once (g x : O) := ∃ u : O, x = g * u ∧ u ∉ principal g

theorem Once.not_square {g x : O} (hg : g ≠ 0) (hi : (principal g).IsPrime)
    (h : Once g x) : ¬LocalSquare (principal g) x := by
  obtain ⟨u,rfl,hu⟩ := h
  rintro ⟨r,hr⟩
  let I := principal g
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 2 r)
  have hm : g*u - b*b ∈ I^2 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_mul (Ideal.Quotient.mk (I^2)) b b,hb,← map_mul,← hr]
    exact sub_self _
  have hb' : b*b ∈ I := by
    have hh := (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0)) hm
    exact (I.sub_mem_iff_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))).mp hh
  have hbI : b ∈ I := (hi.mem_or_mem hb').elim id id
  have hx : g*u ∈ I^2 := by
    simpa using (I^2).add_mem hm (show b*b ∈ I^2 by rw [sq]; exact Ideal.mul_mem_mul hbI hbI)
  rw [show I = Ideal.span {g} from rfl, Ideal.span_singleton_pow, Ideal.mem_span_singleton,sq] at hx
  obtain ⟨v,hv⟩ := hx
  exact hu (Ideal.mem_span_singleton.mpr ⟨v,mul_left_cancel₀ hg (hv.trans (mul_assoc _ _ _))⟩)

theorem Once.mul {g x a : O} (h : Once g x) (hp : (principal g).IsPrime)
    (ha : a ∉ principal g) : Once g (x*a) := by
  obtain ⟨u,rfl,hu⟩ := h
  exact ⟨u*a,mul_assoc _ _ _,fun h' => (hp.mem_or_mem h').elim hu ha⟩

theorem gamma_order :
    Once gammaP gammaP ∧ Once gammaQ gammaQ ∧
    gammaP ∉ principal mateP ∧ gammaQ ∉ principal mateQ := by
  refine ⟨⟨1,(mul_one _).symm,P₀.maximal.isPrime.one_notMem⟩,
    ⟨1,(mul_one _).symm,Q₀.maximal.isPrime.one_notMem⟩,?_,?_⟩
  · rw [P₁.nonzero_iff,P₁_values.2.2.2]; decide +kernel
  · rw [Q₁.nonzero_iff,Q₁_values.2.2.2]; decide +kernel

def branchP := -(1181 : O)*theta
def branchQ := -(797 : O)*theta

theorem branch_factor :
    branch = gammaP*mateP*branchP ∧ branch = gammaQ*mateQ*branchQ := by
  rw [productP,productQ,branch,branchP,branchQ]
  constructor <;> ring

theorem branch_order :
    Once gammaP branch ∧ Once mateP branch ∧ Once gammaQ branch ∧ Once mateQ branch := by
  refine ⟨⟨mateP*branchP,branch_factor.1.trans (mul_assoc _ _ _),?_⟩,
    ⟨gammaP*branchP,by rw [branch_factor.1]; ring,?_⟩,
    ⟨mateQ*branchQ,branch_factor.2.trans (mul_assoc _ _ _),?_⟩,
    ⟨gammaQ*branchQ,by rw [branch_factor.2]; ring,?_⟩⟩
  · rw [P₀.nonzero_iff,branchP,map_mul,map_mul,map_neg,map_ofNat,P₀_values.2.2.2,P₀_values.1]
    decide +kernel
  · rw [P₁.nonzero_iff,branchP,map_mul,map_mul,map_neg,map_ofNat,P₁_values.2.2.2,P₁_values.1]
    decide +kernel
  · rw [Q₀.nonzero_iff,branchQ,map_mul,map_mul,map_neg,map_ofNat,Q₀_values.2.2.2,Q₀_values.1]
    decide +kernel
  · rw [Q₁.nonzero_iff,branchQ,map_mul,map_mul,map_neg,map_ofNat,Q₁_values.2.2.2,Q₁_values.1]
    decide +kernel

theorem trace_order :
    Once gammaP traceP ∧ traceP ∉ principal mateP ∧
    Once mateQ traceQ ∧ traceQ ∉ principal gammaQ := by
  refine ⟨⟨unitP,traceP_factor,?_⟩,?_,⟨unitQ,traceQ_factor,?_⟩,?_⟩
  · rw [P₀.nonzero_iff,unitP_values.1]; decide +kernel
  · rw [P₁.nonzero_iff,traceP_factor,map_mul,P₁_values.2.2.2,unitP_values.2]; decide +kernel
  · rw [Q₁.nonzero_iff,unitQ_values.2]; decide +kernel
  · rw [Q₀.nonzero_iff,traceQ_factor,map_mul,Q₀_values.2.2.2,unitQ_values.1]; decide +kernel

def passes (p : ℕ) (x : O) := ∀ I : Ideal O, I.IsPrime → (p : O) ∈ I → LocalSquare I x

def choiceProduct (t : O) (i j : Bool) := (if i then branch else 1) * (if j then t else 1)

theorem uniqueP (i j : Bool) :
    passes 797 (gammaP * choiceProduct traceP i j) ↔ i = false ∧ j = true := by
  have hP := P₀.maximal.isPrime
  have hP' := P₁.maximal.isPrime
  have hm := ((primesP (principal gammaP)).mpr (.inl rfl)).2
  have hm' := ((primesP (principal mateP)).mpr (.inr rfl)).2
  have h0 : gammaP ≠ 0 := fun h => gamma_order.2.2.1 (h.symm ▸ Ideal.zero_mem _)
  have h1 : mateP ≠ 0 := by
    intro h
    have he := productP
    rw [h,mul_zero] at he
    norm_num at he
  cases i <;> cases j <;> simp [choiceProduct]
  · exact fun h => gamma_order.1.not_square h0 hP (h _ hP hm)
  · exact gammaP_passes
  · rw [mul_comm]
    exact fun h => (branch_order.2.1.mul hP' gamma_order.2.2.1).not_square h1 hP' (h _ hP' hm')
  · rw [mul_comm]
    exact fun h => ((branch_order.2.1.mul hP' trace_order.2.1).mul hP'
      gamma_order.2.2.1).not_square h1 hP' (h _ hP' hm')

theorem uniqueQ (i j : Bool) :
    passes 1181 (gammaQ * choiceProduct traceQ i j) ↔ i = true ∧ j = true := by
  have hQ := Q₀.maximal.isPrime
  have hQ' := Q₁.maximal.isPrime
  have hm := ((primesQ (principal gammaQ)).mpr (.inl rfl)).2
  have hm' := ((primesQ (principal mateQ)).mpr (.inr rfl)).2
  have h0 : gammaQ ≠ 0 := fun h => gamma_order.2.2.2 (h.symm ▸ Ideal.zero_mem _)
  have h1 : mateQ ≠ 0 := by
    intro h
    have he := productQ
    rw [h,mul_zero] at he
    norm_num at he
  cases i <;> cases j <;> simp [choiceProduct]
  · exact fun h => gamma_order.2.1.not_square h0 hQ (h _ hQ hm)
  · exact fun h => (gamma_order.2.1.mul hQ trace_order.2.2.2).not_square h0 hQ (h _ hQ hm)
  · rw [mul_comm]
    exact fun h => (branch_order.2.2.2.mul hQ' gamma_order.2.2.2).not_square h1 hQ' (h _ hQ' hm')
  · exact gammaQ_passes

end
end Seven.Descent.FirstPair
