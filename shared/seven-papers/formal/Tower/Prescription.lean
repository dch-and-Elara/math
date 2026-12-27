import Tower.Frobenius

namespace Seven.Tower.SignAction
open Seven.Characters IntermediateField Seven.Tower.Primes.Data
noncomputable section

variable {K : IntermediateField ℚ L} {I : Type}

/-- No prescribed lift of an arithmetic Frobenius to an infinite
extension is assumed. A single finite Galois closure suffices. -/
theorem prescribe_euler [Fintype I] [FiniteDimensional ℚ K] (ch : Chebotarev) (σ : Aut)
    (r : I → O) (sq : ∀ i, (r i).val^2 ∈ K) (ne : ∀ i, (r i).val ≠ 0)
    (stable : ∀ i, σ ((r i).val ^ 2) ∈ K)
    (invol : ∀ i, σ (σ ((r i).val ^ 2)) = (r i).val ^ 2)
    (sep : Separating K (fun i => (r i).val ^ 2 * σ ((r i).val ^ 2)))
    (want : I → Bool) (b : ℕ) :
    ∃ (p : ℕ) (P : Ideal O), p.Prime ∧ b < p ∧ AtPrime K p P σ ∧
    (Odd p → ∀ i, (2:O)*(r i)^2 ∉ P → euler p P ((r i)^2) = want i) := by
  classical
  let t i := (r i).val
  let u i := fixedSign σ (t i) ^^ want i
  obtain ⟨g,matchK,signs⟩ := prescribe (r := t) σ sq ne stable sep (fun i => bit (u i))
  let s := Finset.univ.image t ∪ Finset.univ.image (g ∘ t)
  obtain ⟨p,P,N,hp,hb,inc,extra,h⟩ := ch.extra K s g b
  refine ⟨p,P,hp,hb,h.restrict inc matchK,fun odd i unit => ?_⟩
  have ht : t i ∈ N := extra _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have ht' : g (t i) ∈ N := extra _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (g ∘ t) (Finset.mem_univ i)))
  have gg : g (g ((r i).val ^ 2)) = (r i).val ^ 2 := by
    rw [matchK _ (sq i),matchK _ (stable i),invol]
  rw [euler_eq h ht ht' gg odd unit,changeSign g σ _ (u i) (ne i) (invol i) (signs i)]
  simp [u,t]

theorem radical (a : O) : ∃ x : O, x^2 = a := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq a.val (show 0 < 2 by decide)
  have h : IsIntegral ℤ (x^2) := hx.symm ▸ a.property
  exact ⟨⟨x,IsIntegral.of_pow (by decide : 0 < 2) h⟩,Subtype.ext hx⟩

/-- A private unramified prime above i has the two conjugate pairs
of the degree-four field at different vertices of the square. -/
theorem twin_places {a : I → L} (mem : ∀ i, a i ∈ K) (ne : ∀ i, a i ≠ 0)
    (σ : Aut) (stable : ∀ i, σ (a i) ∈ K)
    (tw : ∀ i, ∃ v w : Place K, (∀ j, v.ord (a j) = w.ord (a j)) ∧
      v.ord (a i) = 1 ∧ (v.ord (σ (a i)) = 0 ∨ w.ord (σ (a i)) = 0) ∧
      ∀ j, j ≠ i → v.ord (a j) = 0 ∧ v.ord (σ (a j)) = 0 ∧ w.ord (σ (a j)) = 0) :
    Separating K (fun i => a i * σ (a i)) := by
  intro i
  obtain ⟨v,w,h,h1,disj,other⟩ := tw i
  have eq (z : Place K) (j : I) := z.mul (mem j) (stable j) (ne j)
    ((map_ne_zero_iff _ σ.injective).mpr (ne j))
  rcases disj with dv|dw
  · refine ⟨v,by rw [eq,h1,dv,add_zero],fun j hj => ?_⟩
    rw [eq,(other j hj).1,(other j hj).2.1,add_zero]
  · refine ⟨w,by rw [eq,← h,h1,dw,add_zero],fun j hj => ?_⟩
    rw [eq,← h,(other j hj).1,(other j hj).2.2,add_zero]

#print axioms prescribe_euler
end
end Seven.Tower.SignAction
