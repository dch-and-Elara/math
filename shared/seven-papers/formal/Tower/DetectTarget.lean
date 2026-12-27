import Tower.DetectLabels
import Tower.DetectArchive
import Tower.SixHits

namespace Seven.Tower.Detection
open Seven.Descent.Global Seven.Tower.Height Seven.Tower.Primes Seven.Tower.Primes.Data
open Seven.Tower.PlaneLift
noncomputable section
variable {F : Data} {n : ℕ} {e : EmbeddingQ}
  {A T G : Type} [AddCommGroup A] [AddCommGroup T] [AddCommGroup G]

/-- Global Kummer exactness at H¹(K,J[2]), written in projected
    squareclasses. j is the inclusion of the two-primary Sha in H¹(K,J). -/
structure Target (F : Data) (n : ℕ) (e : EmbeddingQ) (A T G : Type)
    [AddCommGroup A] [AddCommGroup T] [AddCommGroup G] where
  points : PointModel F n (modelPoint e) 1 A
  δ : Additive (Sq (F.At n e)) →+ G
  exactness : points.κ.range = δ.ker
  j : T →+ G
  inj : Function.Injective j

namespace Target
variable (R : Target F n e A T G)

def push (c : Sq E) : G :=
  R.δ (Additive.ofMul (sqMap (F.embed n e) c))

theorem push_mul (x y : Sq E) : R.push (x*y) = R.push x + R.push y := by
  unfold push
  rw [map_mul,← map_add]
  rfl

theorem push_one : R.push 1 = 0 := by
  unfold push
  rw [map_one]
  exact R.δ.map_zero

theorem push_two (x : Sq E) : R.push x + R.push x = 0 := by
  rw [← R.push_mul,sq_id,R.push_one]

theorem detect [Finite A] (avoid : ¬ F.good 85121) {labels : V →+ T}
    (image : ∀ v, R.j (labels v) = R.push (cl (old v))) :
    F.Detect n (modelPoint e) labels := by
  intro v hv
  have hk : Additive.ofMul (sqMap (F.embed n e) (cl (old v))) ∈ R.δ.ker := by
    rw [AddMonoidHom.mem_ker]
    exact (image v).symm.trans (by rw [hv,map_zero])
  rw [← R.exactness] at hk
  obtain ⟨x,hx⟩ := hk
  apply F.class_test n e v
  rcases R.points.image avoid (model_satisfied e) one_ne_zero x with h|h
  · exact .inl (congrArg Additive.toMul (hx.symm.trans h))
  · exact .inr ((congrArg Additive.toMul (hx.symm.trans h)).trans R.points.evaluation)

def bit (x : T) (hx : x+x = 0) : Height.Bit →+ T where
  toFun i := if selected i then x else 0
  map_zero' := by simp [selected]
  map_add' i j := by
    fin_cases i <;> fin_cases j
    · exact (zero_add (0:T)).symm
    · exact (zero_add x).symm
    · exact (add_zero x).symm
    · exact hx.symm

theorem preimage {t : T} {a : E} (ht : R.j t = R.push (cl a)) :
    t+t = 0 := by
  apply R.inj
  rw [map_add,ht,R.push_two,map_zero]

theorem component {t : T} {a : E} (ht : R.j t = R.push (cl a)) (i : Height.Bit) :
    R.j (bit t (R.preimage ht) i) = R.push (cl (if selected i then a else 1)) := by
  by_cases hh : selected i
  · simp [bit,hh,ht]
  · simp [bit,hh,cl_one,R.push_one]

def triple {x y u : T} (hx : R.j x = R.push (cl 19)) (hy : R.j y = R.push (cl 79))
    (hu : R.j u = R.push (cl h)) : V →+ T :=
  (bit x (R.preimage hx)).coprod ((bit y (R.preimage hy)).coprod (bit u (R.preimage hu)))

theorem triple_image {x y u : T} (hx : R.j x = R.push (cl 19)) (hy : R.j y = R.push (cl 79))
    (hu : R.j u = R.push (cl h)) (v : V) :
    R.j (R.triple hx hy hu v) = R.push (cl (old v)) := by
  simp only [triple,AddMonoidHom.coprod_apply,map_add,R.component hx,R.component hy,R.component hu,
    ← R.push_mul]
  have a : (if selected v.1 then (19 : E) else 1) ≠ 0 := by split <;> norm_num
  have b : (if selected v.2.1 then (79 : E) else 1) ≠ 0 := by split <;> norm_num
  have c : (if selected v.2.2 then h else 1) ≠ 0 := by split <;> simp [h_ne]
  rw [← cl_mul b c,← cl_mul a (mul_ne_zero b c),← mul_assoc]
  congr 2
  simp [old,label,h,map_ofNat,apply_ite (algebraMap ℚ Original)]

end Target
end
#print axioms Target.detect
#print axioms Target.triple_image
end Seven.Tower.Detection