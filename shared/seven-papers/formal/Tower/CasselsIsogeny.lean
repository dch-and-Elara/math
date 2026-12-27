import Tower.CasselsKernel

namespace Seven.Tower.Norm
noncomputable section

namespace Resolution

variable {Y T Y' T' : Type} [AddCommGroup Y] [AddCommGroup T]
    [AddCommGroup Y'] [AddCommGroup T'] {E : Resolution Y T} {D : Resolution Y' T'}
    {g : Y →+ Y'} {f : T →+ T'}

theorem Principal.prod (h : E.Principal) (k : D.Principal) : (E.prod D).Principal := by
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := h x
  obtain ⟨v,hv⟩ := k y
  exact ⟨(u,v),hu,hv⟩

theorem Principal.map (h : E.Principal) (A : E.Arrow D g f) (onto : Function.Surjective A.w) :
    D.Principal := by
  intro y
  obtain ⟨x,rfl⟩ := onto y
  obtain ⟨z,hz⟩ := h x
  exact ⟨_,A.cob _ _ hz⟩

end Resolution

namespace Coeff
variable {S : Sites} (C : Coeff S) (χ : S.G → Bool)

theorem single_zero (z : C.resolution.Z) (h : (z,0) ∈ C.resolution.B) : z = 0 := by
  change z.val - C.boundary 0 = 0 at h
  rw [map_zero,sub_zero] at h
  exact Subtype.ext h

theorem pair_zero (z : (C.resolution.prod (C.twist χ).resolution).Z)
    (h : (z,0) ∈ (C.resolution.prod (C.twist χ).resolution).B) : z = 0 :=
  Prod.ext (C.single_zero z.1 h.1) ((C.twist χ).single_zero z.2 h.2)

theorem trace_onto (half : ∀ x : C.M, ∃ a, a+a = x) :
    Function.Surjective (C.forward χ).w := by
  rintro ⟨x,y⟩
  change C.M at x y
  obtain ⟨a,ha⟩ := half (x+y)
  refine ⟨(a,x-a),?_⟩
  change (a+(x-a),a-(x-a)) = (x,y)
  exact Prod.ext (by abel) (by rw [show a-(x-a) = (a+a)-x by abel,ha]; abel)

theorem diagonal_onto (half : ∀ x : C.M, ∃ a, a+a = x) :
    Function.Surjective (C.backward χ).w := by
  rintro ⟨x,y⟩
  change C.M at x y
  obtain ⟨a,ha⟩ := half (x+y)
  refine ⟨(a,x-a),?_⟩
  change (a+(x-a),a+ -(x-a)) = (x,y)
  exact Prod.ext (by abel) (by rw [show a+ -(x-a) = (a+a)-x by abel,ha]; abel)

/-- Geometric surjectivity is needed only for doubling. The twisted and
induced modules retain all their own local solubility conditions. -/
theorem cassels_kernels (half : ∀ x : C.M, ∃ a, a+a = x)
    (h : C.resolution.Principal) (k : (C.twist χ).resolution.Principal) :
    Nonempty ((C.forward χ).KernelSel ≃+ (C.forward χ).Sel) ∧
    Nonempty ((C.backward χ).KernelSel ≃+ (C.backward χ).Sel) := by
  have b := C.diagonal_onto χ half
  have l := h.prod k
  have u := l.map (C.backward χ) b
  exact ⟨⟨(C.forward χ).kernelEquiv u (C.pair_zero χ) (C.trace_onto χ half)⟩,
    ⟨(C.backward χ).kernelEquiv l ((C.induced χ).single_zero) b⟩⟩

end Coeff
end
#print axioms Coeff.cassels_kernels
end Seven.Tower.Norm
