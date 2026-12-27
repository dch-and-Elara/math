import Tower.UniformSeedSigns

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive
open Seven.Tower.LocalGlobal Seven.Tower.SignAction
noncomputable section

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
  {L : PlaceQ → Type*} [∀ l, AddCommGroup (L l)] {loc : ∀ l, G →+ L l} {δ : H →+ G}

lemma finite_fibre_eq {a : Side} {p : ℕ} {x y : Fibre a (p+1)} (h : x*y = 1) : x = y := by
  funext v
  exact (sq_eq _ _).mp (congrFun h v)

lemma archived_seed_witness (SB : DescentMaps loc δ B5)
    (row : LocalRow) (hr : row ∈ B5.localRows) (x : O .B)
    (hx : (x:K .B) ∈ row.witnesses.map (fun w => w.squareclassRepresentative B5.twist
      (FirstPair.theta : FirstPair.K))) : localize .B row.place (image x) ∈ SB.kummer row.place := by
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp hx
  apply local_points (first_mem .B false false) SB hr
  apply List.mem_map.mpr
  refine ⟨w,hw,?_⟩
  have hθ : Global.theta .B = (thetaB:K .B) := by decide +kernel
  change localize .B row.place (cl (w.squareclassRepresentative B5.twist (Global.theta .B))) = _
  rw [hθ]
  exact congrArg (fun t : K .B => localize .B row.place (cl t)) eq

theorem archived_seed_generator (SB : DescentMaps loc δ B5) (c : Bool) :
    localize .B (seed c) (seedClass c) ∈ SB.kummer (seed c) := by
  have hp : FirstPair.rowP ∈ B5.localRows := List.getElem_mem (l := B5.localRows) (n := 5) _
  have hq : FirstPair.rowQ ∈ B5.localRows := List.getElem_mem (l := B5.localRows) (n := 6) _
  have wP := archived_seed_witness SB FirstPair.rowP hp FirstPair.traceP (by decide +kernel)
  have wQ := archived_seed_witness SB FirstPair.rowQ hq FirstPair.traceQ (by decide +kernel)
  have bQ := archived_seed_witness SB FirstPair.rowQ hq FirstPair.branch (by decide +kernel)
  cases c
  · change localize .B 797 (image FirstPair.gammaP) ∈ SB.kummer 797
    have h : localize .B 797 (image (FirstPair.gammaP*FirstPair.traceP)) = 1 := by
      apply (finite_square _).mpr
      intro w
      exact FirstPair.gammaP_passes _ (maximal w.val.prime).isPrime
        (Ideal.mem_span_singleton.mpr ((packets .B (by decide : 797 ∈ support)).all _ w.property).2)
    have nz : (FirstPair.traceP : O .B) ≠ 0 := fun e => FirstPair.trace_order.2.1 (e ▸ Ideal.zero_mem _)
    let γ : O .B := FirstPair.gammaP
    let trace : O .B := FirstPair.traceP
    change localize .B 797 (image (γ * trace)) = 1 at h
    rw [img_mul (show γ ≠ 0 from (seedPlace false).prime.ne_zero) (show trace ≠ 0 from nz),map_mul] at h
    have e := finite_fibre_eq (p := 796) h
    exact e.symm ▸ wP
  · change localize .B 1181 (image FirstPair.gammaQ) ∈ SB.kummer 1181
    have h : localize .B 1181 (image (FirstPair.gammaQ*(FirstPair.branch*FirstPair.traceQ))) = 1 := by
      apply (finite_square _).mpr
      intro w
      exact FirstPair.gammaQ_passes _ (maximal w.val.prime).isPrime
        (Ideal.mem_span_singleton.mpr ((packets .B (by decide : 1181 ∈ support)).all _ w.property).2)
    have nz : (FirstPair.traceQ : O .B) ≠ 0 := fun e => FirstPair.trace_order.2.2.2 (e ▸ Ideal.zero_mem _)
    have bn : (FirstPair.branch : O .B) ≠ 0 := branch_ne_zero (τ := 941257) (by decide)
    let γ : O .B := FirstPair.gammaQ
    let trace : O .B := FirstPair.traceQ
    let branch : O .B := FirstPair.branch
    change localize .B 1181 (image (γ * (branch * trace))) = 1 at h
    have hn := show trace ≠ 0 from nz
    have hb := show branch ≠ 0 from bn
    rw [img_mul (show γ ≠ 0 from (seedPlace true).prime.ne_zero) (mul_ne_zero hb hn),img_mul hb hn,map_mul,map_mul] at h
    have e := finite_fibre_eq (p := 1180) h
    exact e.symm ▸ (SB.kummer 1181).mul_mem bQ wQ

variable {ps : List ℕ} {n : ℕ} {v : Index n → ℕ} {g : Index n → O .B} {d : ℤ}

theorem BChart.diagonal_of_generator
    {A : UniformDescent (ps := ps) .B d v (fun _ => SplitCoord) loc δ}
    {s : ∀ i, Split (v i) (g i)} (C : BChart A s) (i : Index n)
    (mem : A.newLoc i (image (g i)) ∈ A.newImage i) : C.diag A s i = false := by
  rw [C.localize] at mem
  have eq : (C.coords i).map (image (g i)) =
      (coord true (readBit ((C.coords i).unit false (image (g i)))),
       coord false (readBit ((C.coords i).unit true (image (g i))))) := by
    simp only [BCoordinates.map,MonoidHom.prod_apply,ord_apply,vbit_self (s i).left,
      vbit_unit (s i).right (s i).rev,coord,tok_read]
  rw [eq] at mem
  have h := (split_membership _ _ (C.bound i) (C.branch i) (C.trace i) false true _ _).mp mem
  have h' : readBit ((C.coords i).unit false (image (g i))) = C.l i := congrArg Prod.fst h
  rw [BChart.diag,h',Bool.xor_self]

section Seed
open Seven.Tower.Primes

variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
  {I : FieldInputs N} (F : PrimeFamily I)

def archiveSeedDescent (SB : DescentMaps loc δ B5)
    (coords : ∀ i : Index 1, Fibre .B (seed i.2) ≃* SplitCoord) :
    UniformDescent (ps := oldPlaces false false) .B B5.twist (fun i : Index 1 => seed i.2)
      (fun _ => SplitCoord) loc δ :=
  archiveDescent SB (valid_oldPlaces false false) (fun i => by cases i.2 <;> decide) coords

theorem archiveSeedDiagonal (SB : DescentMaps loc δ B5)
    (coords : ∀ i : Index 1, Fibre .B (seed i.2) ≃* SplitCoord)
    (C : BChart (archiveSeedDescent SB coords) (fun i => F.split (seed i.2) (F.good_seed i.2)))
    (i : Index 1) : C.diag (archiveSeedDescent SB coords) _ i = false := by
  apply C.diagonal_of_generator
  change (coords i) (localize .B (seed i.2) (image (F.gen (seed i.2)))) ∈
    (SB.kummer (seed i.2)).map (coords i).toMonoidHom
  rw [F.seed_gen]
  exact ⟨_,archived_seed_generator SB i.2,rfl⟩

end Seed

#print axioms archived_seed_generator
#print axioms BChart.diagonal_of_generator
#print axioms archiveSeedDiagonal
end
end Seven.Tower.Uniform
