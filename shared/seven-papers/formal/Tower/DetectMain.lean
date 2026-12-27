import Tower.DetectLeaves
import Tower.DetectColumns
import Tower.DetectSelmer

namespace Seven.Tower.Detection
open Seven.Descent Seven.Descent.Global Seven.Characters Seven.Tower.Height
open Seven.Tower.Primes Seven.Tower.Primes.Data Seven.Tower.Norm
noncomputable section

theorem old_x : old (1,0,0) = 19 := by decide +kernel
theorem old_y : old (0,1,0) = 79 := by decide +kernel
theorem old_u : old (0,0,1) = h := by decide +kernel

variable {F : Data} {m : ℕ} {e : EmbeddingQ}
  {A T G : Type} [AddCommGroup A] [AddCommGroup T] [AddCommGroup G]
  {S : Cube (m+2) → Type} [∀ i, AddCommGroup (S i)]
  (R : Target F (m+2) e A T G) (D : Components S T)

/-- Produce all six preimages, comparing them in the same Weil–Châtelet
group. The three label values are constructed from these preimages. -/
theorem construct [Finite A] (avoid : ¬ F.good 85121)
    (a : Leaf R D (headChar m 1 0) Archive.J1)
    (b : Leaf R D (headChar m 0 1) Archive.J2)
    (c : Leaf R D (headChar m 1 1) Archive.J3) :
    ∃ labels : V →+ T, SixHits D labels ∧ F.Detect (m+2) (modelPoint e) labels := by
  obtain ⟨ha,hb,hc⟩ := twists F m
  obtain ⟨ay,day,pay⟩ := a.send (t:=79) avoid ha (F.embed _ e)
    (root_match F _ e) (lift_column run1 a.maps J1_79)
  change R.j (D.res _ ay) = R.push (cl 79) at pay
  obtain ⟨au,dau,pau⟩ := a.send (t:=h) avoid ha (F.embed _ e)
    (root_match F _ e) (lift_column run1 a.maps J1_h)
  change R.j (D.res _ au) = R.push (cl h) at pau
  obtain ⟨bx,dbx,pbx⟩ := b.send (t:=19) avoid hb (F.embed _ e)
    (root_match F _ e) (lift_column run2 b.maps J2_19)
  change R.j (D.res _ bx) = R.push (cl 19) at pbx
  obtain ⟨bu,dbu,pbu⟩ := b.send (t:=h) avoid hb (F.embed _ e)
    (root_match F _ e) (lift_column run2 b.maps J2_h)
  change R.j (D.res _ bu) = R.push (cl h) at pbu
  obtain ⟨cx,dcx,pcx⟩ := c.send (t:=19) avoid hc (F.embed _ e)
    (root_match F _ e) (lift_column run3 c.maps J3_19)
  change R.j (D.res _ cx) = R.push (cl 19) at pcx
  obtain ⟨cy,dcy,pcy⟩ := c.send (t:=79) avoid hc (F.embed _ e)
    (root_match F _ e) (lift_column run3 c.maps J3_79)
  change R.j (D.res _ cy) = R.push (cl 79) at pcy
  let labels := R.triple pbx pay pau
  have he : ∀ v, R.j (labels v) = R.push (cl (old v)) := R.triple_image pbx pay pau
  have hx := he (1,0,0)
  have hy := he (0,1,0)
  have hu := he (0,0,1)
  rw [old_x] at hx
  rw [old_y] at hy
  rw [old_u] at hu
  refine ⟨labels,?_,R.detect avoid he⟩
  exact ⟨⟨ay,day,R.inj (pay.trans hy.symm)⟩,⟨au,dau,R.inj (pau.trans hu.symm)⟩,
    ⟨bx,dbx,R.inj (pbx.trans hx.symm)⟩,⟨bu,dbu,R.inj (pbu.trans hu.symm)⟩,
    ⟨cx,dcx,R.inj (pcx.trans hx.symm)⟩,⟨cy,dcy,R.inj (pcy.trans hy.symm)⟩⟩

end
#print axioms construct
end Seven.Tower.Detection
