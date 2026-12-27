import Tower.ActualShapiro
import Tower.ActualPoints
import Tower.NormCurveStep

namespace Seven.Tower.Compare
open Seven.Tower.Norm Seven.Characters
noncomputable section

/-- Data for the restriction/coinduction construction in `ActualShapiro`.
The same formulas work for the signed action and for a quadratic step. -/
structure Quotient {S : Sites} (C : Coeff S) [∀ v, Group (S.Gv v)] (n : ℕ) where
  π : S.G → Cube n
  mul : ∀ g h, π (g*h) = π g + π h
  lc : IsLocallyConstant π
  onto : Function.Surjective π
  act_one : ∀ x, C.act 1 x = x
  act_mul : ∀ g h x, C.act (g*h) x = C.act g (C.act h x)
  local_mul : ∀ v g h x, C.localAct v (g*h) x = C.localAct v g (C.localAct v h x)
  res_mul : ∀ v g h, S.res v (g*h) = S.res v g * S.res v h
  equiv_local : ∀ v g x, C.embed v (C.act (S.res v g) x) = C.localAct v g (C.embed v x)

namespace Quotient
variable {S : Sites} {C : Coeff S} [∀ v, Group (S.Gv v)] {n : ℕ} (Q : Quotient C n)

@[simp] theorem unit : Q.π 1 = 0 := by
  have h := Q.mul 1 1
  simp only [one_mul] at h
  exact add_left_cancel (show Q.π 1 + Q.π 1 = Q.π 1 + 0 by rw [← h,add_zero])

@[simp] theorem inv (g : S.G) : Q.π g⁻¹ = Q.π g := by
  refine add_right_cancel (b := Q.π g) ?_
  rw [← Q.mul,inv_mul_cancel,Q.unit,cube_add_self]

def H : Subgroup S.G where
  carrier := {g | Q.π g = 0}
  one_mem' := Q.unit
  mul_mem' := by
    intro g h hg hh
    change Q.π (g*h) = 0
    rw [Q.mul,show Q.π g = 0 from hg,show Q.π h = 0 from hh,zero_add]
  inv_mem' := fun {g} h => (Q.inv g).trans h

def lift (i : Cube n) : S.G := if i = 0 then 1 else (Q.onto i).choose

@[simp] theorem proj (i : Cube n) : Q.π (Q.lift i) = i := by
  unfold lift
  split
  · rename_i h
    rw [h,Q.unit]
  exact (Q.onto i).choose_spec

@[simp] theorem lift_zero : Q.lift 0 = 1 := by simp [lift]

def link (i : Cube n) (g : S.G) : Q.H :=
  ⟨Q.lift i * g * (Q.lift (i + Q.π g))⁻¹, by
    change Q.π _ = 0
    rw [Q.mul,Q.mul,Q.inv,Q.proj,Q.proj,cube_add_self]⟩

theorem chain (i : Cube n) (g h : S.G) :
    Q.link i (g*h) = Q.link i g * Q.link (i+Q.π g) h := by
  apply Subtype.ext
  simp only [link,Subgroup.coe_mul,Q.mul,add_assoc]
  group

theorem at_zero (g : Q.H) : Q.link 0 g.val = g := by
  apply Subtype.ext
  simp [link,show Q.π g.val = 0 from g.property]

include Q in
theorem cancel (g : S.G) (x : C.M) : C.act g⁻¹ (C.act g x) = x := by
  rw [← Q.act_mul,inv_mul_cancel,Q.act_one]


abbrev W := C.weil Q.π
abbrev ResV (v : S.V) (g : S.Gv v) : S.G := S.res v g
def trivialAt (v : S.V) := {g : S.Gv v // Q.π (ResV v g) = 0}

def shifted (v : S.V) (i : Cube n) (g : Q.trivialAt v) : Q.H :=
  ⟨Q.lift i * ResV v g.val * (Q.lift i)⁻¹, by
    change Q.π _ = 0
    rw [Q.mul,Q.mul,Q.inv,g.property,add_zero,cube_add_self]⟩

/-- A redundant enumeration of the local tests. Each embedding of the
top field at v is allowed. Conjugate places merely repeat a test. -/
abbrev localSites : Sites where
  G := Q.H
  group := inferInstance
  top := inferInstance
  V := S.V × Cube n
  Gv u := Q.trivialAt u.1
  res u := Q.shifted u.1 u.2

abbrev onField : Coeff Q.localSites where
  M := C.M
  ab := inferInstance
  act g := C.act (g : Q.H).val
  L u := C.L u.1
  abv _ := inferInstance
  embed u := (C.embed u.1).comp (C.act (Q.lift u.2)⁻¹)
  localAct u g := C.localAct u.1 (g : Q.trivialAt u.1).val

theorem fieldEquivariant (u : Q.localSites.V) (g : Q.localSites.Gv u) (x : C.M) :
    Q.onField.embed u (Q.onField.act (Q.localSites.res u g) x) =
      Q.onField.localAct u g (Q.onField.embed u x) := by
  change C.embed u.1 (C.act (Q.lift u.2)⁻¹
    (C.act (Q.lift u.2 * S.res u.1 g.val * (Q.lift u.2)⁻¹) x)) = _
  rw [← Q.act_mul,show (Q.lift u.2)⁻¹ * (Q.lift u.2 * S.res u.1 g.val * (Q.lift u.2)⁻¹) =
      S.res u.1 g.val * (Q.lift u.2)⁻¹ by group,Q.act_mul,Q.equiv_local]
  rfl

lemma crossed (x : Q.W.cycles) (g h : S.G) (i : Cube n) :
    x.val (g*h) i = x.val g i + C.act g (x.val h (i + Q.π g)) :=
  congrFun (x.property.2.1 g h) i

lemma projected (x : Q.W.cycles) (g : Q.H) (i : Cube n) (t : S.G)
    (eq : g.val * Q.lift i = Q.lift i * t) :
    C.act (Q.lift i)⁻¹ (x.val g.val 0) =
      x.val t i - (C.act t (C.act (Q.lift i)⁻¹ (x.val (Q.lift i) 0)) -
        C.act (Q.lift i)⁻¹ (x.val (Q.lift i) 0)) := by
  have h := Q.crossed x g.val (Q.lift i) 0
  rw [eq,Q.crossed,Q.proj,zero_add,show Q.π g.val = 0 from g.property,zero_add] at h
  have e : (Q.lift i)⁻¹ * g.val = t * (Q.lift i)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← eq,mul_assoc,mul_inv_cancel,mul_one]
  apply_fun C.act (Q.lift i)⁻¹ at h
  rw [map_add,map_add,Q.cancel,← Q.act_mul _ g.val,e,Q.act_mul t] at h
  rw [eq_sub_iff_add_eq,← add_sub_assoc,← h,add_comm]
  abel

lemma local_project (x : Q.W.cycles) (v : S.V) (i : Cube n) :
    ∃ t : C.L v, ∀ g : Q.trivialAt v, C.embed v
        (C.act (Q.lift i)⁻¹ (x.val (Q.shifted v i g).val 0)) =
      C.localAct v g.val t - t := by
  obtain ⟨b,hb⟩ := x.property.2.2.1 v
  let u := C.act (Q.lift i)⁻¹ (x.val (Q.lift i) 0)
  refine ⟨b i - C.embed v u, fun g => ?_⟩
  have he : (Q.shifted v i g).val * Q.lift i = Q.lift i * ResV v g.val := by
    simp [shifted]
  have hv := congrFun (hb g.val) i
  change C.embed v (x.val (ResV v g.val) (i+0)) =
    C.localAct v g.val (b (i + Q.π (ResV v g.val))) - b i at hv
  rw [add_zero,g.property,add_zero] at hv
  rw [Q.projected x _ _ _ he,map_sub,hv,map_sub,map_sub]
  have hc : C.embed v (C.act (ResV v g.val) u) =
      C.localAct v g.val (C.embed v u) := Q.equiv_local v g.val u
  rw [hc]
  abel

def ev (x : Q.W.cycles) : Q.H → C.M := fun g => x.val g.val 0

lemma ev_boundary (x : Q.W.cycles) (a : Cube n → C.M) (d : ℕ)
    (h : Q.W.boundary a = d • x.val) :
    Q.onField.boundary (a 0) = d • Q.ev x := by
  funext g
  have e := congrFun (congrFun h (g : Q.H).val) 0
  change C.act g.val (a (0+Q.π g.val)) - a 0 = d • x.val g.val 0 at e
  rw [show Q.π g.val = 0 from g.property,zero_add] at e
  exact e

def restrictCycles : Q.W.cycles →+ Q.onField.cycles where
  toFun x := ⟨Q.ev x,by
    obtain ⟨hx,_,_,k,a,ha⟩ := x.property
    refine ⟨?_,?_,fun u => Q.local_project x u.1 u.2,k,a 0,Q.ev_boundary x a _ ha⟩
    · exact (hx.comp (fun t => t 0)).comp_continuous (continuous_subtypeVal (p:= (· ∈ Q.H)))
    · intro g h
      have hh := Q.crossed x (g : Q.H).val (h : Q.H).val 0
      rw [show Q.π g.val = 0 from g.property,zero_add] at hh
      exact hh⟩
  map_add' _ _ := rfl
  map_zero' := rfl

lemma respects : Q.W.principal ≤ Q.onField.principal.comap Q.restrictCycles := by
  rintro x ⟨a,ha⟩
  refine ⟨a 0,?_⟩
  have h := Q.ev_boundary x a 1 (by rw [one_smul]; exact ha)
  rw [one_smul] at h
  exact h

def restrictClasses : Q.W.Classes →+ Q.onField.Classes :=
  QuotientAddGroup.map _ _ Q.restrictCycles Q.respects

variable [IsTopologicalGroup S.G]

open Filter Topology

def coind (z : Q.onField.cycles) (g : S.G) (i : Cube n) : C.M :=
  C.act (Q.lift i)⁻¹ (z.val (Q.link i g))

lemma continuous_link (i : Cube n) : Continuous (Q.link i) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul continuous_id).mul
    ((Q.lc.comp fun k => (Q.lift (i+k))⁻¹).continuous)

lemma coind_lc (z : Q.onField.cycles) : IsLocallyConstant (Q.coind z) := by
  have h (i : Cube n) : IsLocallyConstant fun g => Q.coind z g i :=
    ((show IsLocallyConstant (z.val : Q.H → C.M) from z.property.1).comp_continuous
      (Q.continuous_link i)).comp (C.act (Q.lift i)⁻¹)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hev := (Filter.eventually_all.mpr fun i => (h i).eventually_eq g)
  exact hev.mono fun _ h' => funext h'

lemma cancel_link (i : Cube n) (g : S.G) (x : C.M) :
    C.act (Q.lift i)⁻¹ (C.act (Q.link i g).val x) =
      C.act g (C.act (Q.lift (i+Q.π g))⁻¹ x) := by
  simp only [link,Q.act_mul]
  exact Q.cancel _ _

lemma coind_crossed (z : Q.onField.cycles) (g h : S.G) (i : Cube n) :
    Q.coind z (g*h) i = Q.coind z g i + C.act g (Q.coind z h (i+Q.π g)) := by
  have eq : z.val (Q.link i g * Q.link (i+Q.π g) h) =
      z.val (Q.link i g) + C.act (Q.link i g).val (z.val (Q.link (i+Q.π g) h)) :=
    z.property.2.1 _ _
  unfold coind
  rw [Q.chain,eq,map_add,Q.cancel_link]

lemma coind_primary (z : Q.onField.cycles) :
    ∃ k : ℕ, (2^k : ℕ) • Q.coind z ∈ Q.W.boundary.range := by
  obtain ⟨k,a,ha⟩ := z.property.2.2.2
  refine ⟨k,fun i => C.act (Q.lift i)⁻¹ a,?_⟩
  funext g i
  have e : C.act (Q.link i g).val a - a = (2^k:ℕ) • z.val (Q.link i g) :=
    congrFun ha (Q.link i g)
  change C.act g (C.act (Q.lift (i+Q.π g))⁻¹ a) - C.act (Q.lift i)⁻¹ a =
     (2^k:ℕ) • C.act (Q.lift i)⁻¹ (z.val (Q.link i g))
  rw [← Q.cancel_link,← map_sub,e,map_nsmul]

lemma kernel (x : Q.W.cycles) (a : C.M) (ha : Q.onField.boundary a = Q.ev x) :
    x.val ∈ Q.W.boundary.range := by
  let b (i : Cube n) := a + x.val (Q.lift i) 0
  refine ⟨fun i => C.act (Q.lift i)⁻¹ (b i),?_⟩
  funext g i
  change C.act g (C.act (Q.lift (i+Q.π g))⁻¹ (b (i+Q.π g))) -
    C.act (Q.lift i)⁻¹ (b i) = x.val g i
  rw [← Q.cancel_link,← map_sub]
  have eq : (Q.link i g).val * Q.lift (i+Q.π g) = Q.lift i * g := by simp [link]
  have h := Q.crossed x (Q.link i g).val (Q.lift (i+Q.π g)) 0
  have he : C.act (Q.link i g).val a - a = x.val (Q.link i g).val 0 :=
    congrFun ha (Q.link i g)
  rw [eq,Q.crossed,Q.proj,zero_add,show Q.π (Q.link i g).val = 0 from (Q.link i g).property,
    zero_add,← he] at h
  have hz : C.act (Q.link i g).val (b (i+Q.π g)) - b i =
      C.act (Q.lift i) (x.val g i) := by
    unfold b
    rw [map_add]
    have e := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
    rw [e]
    abel
  rw [hz,Q.cancel]

theorem injection : Function.Injective Q.restrictClasses := by
  have ker (t : Q.W.Classes) (h : Q.restrictClasses t = 0) : t = 0 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective Q.W.principal t
    have hf : Q.restrictCycles x ∈ Q.onField.principal :=
      (QuotientAddGroup.eq_zero_iff _).mp h
    obtain ⟨a,ha⟩ := hf
    exact (QuotientAddGroup.eq_zero_iff _).mpr (Q.kernel x a ha)
  intro a b h
  exact sub_eq_zero.mp (ker (a-b) (by rw [map_sub,h,sub_self]))

lemma coind_local (z : Q.onField.cycles) (v : S.V) :
    ∃ t : Q.W.L v, ∀ g, Q.W.embed v (Q.coind z (S.res v g)) =
      Q.W.localAct v g t - t := by
  let f := fun g i => C.embed v (Q.coind z (ResV v g) i)
  let π := fun g => Q.π (ResV v g)
  have mul (g h : S.Gv v) : ResV v (g*h) = ResV v g * ResV v h :=
    Q.res_mul v g h
  have hm (g h) : π (g*h) = π g + π h := by unfold π; rw [mul,Q.mul]
  have hcross (g h i) : f (g*h) i = f g i + C.localAct v g (f h (i+π g)) := by
    unfold f
    rw [mul,Q.coind_crossed,map_add]
    exact congrArg (_ + ·) (Q.equiv_local v g _)
  have hz (i) : ∃ x, ∀ g, π g = 0 → f g i = C.localAct v g x - x := by
    obtain ⟨a,ha⟩ := z.property.2.2.1 (v,i)
    refine ⟨a,fun g hg => ?_⟩
    have e : Q.link i (ResV v g) = Q.shifted v i ⟨g,hg⟩ := by
      apply Subtype.ext
      simp only [link,shifted,show Q.π (ResV v g) = 0 from hg,add_zero]
    unfold f coind
    rw [e]
    exact ha ⟨g,hg⟩
  obtain ⟨x,hx⟩ := OrbitGluing.glue π hm (C.localAct v) (Q.local_mul v) f hcross hz
  refine ⟨x,fun g => ?_⟩
  funext i
  change f g (i+0) = _
  rw [add_zero]
  exact hx g i

def modelCycle (z : Q.onField.cycles) : Q.W.cycles :=
  ⟨Q.coind z,Q.coind_lc z,fun g h => funext (Q.coind_crossed z g h),
    Q.coind_local z,Q.coind_primary z⟩

theorem surjection : Function.Surjective Q.restrictClasses := by
  intro y
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective Q.onField.principal y
  refine ⟨Q.W.cls (Q.modelCycle z),?_⟩
  change Q.onField.cls (Q.restrictCycles (Q.modelCycle z)) = Q.onField.cls z
  apply congrArg
  apply Subtype.ext
  funext g
  change C.act (Q.lift 0)⁻¹ (z.val (Q.link 0 g.val)) = z.val g
  rw [Q.at_zero,Q.lift_zero,inv_one,Q.act_one]

def shapiro : Q.W.Classes ≃+ Q.onField.Classes :=
  AddEquiv.ofBijective Q.restrictClasses ⟨Q.injection,Q.surjection⟩

omit [IsTopologicalGroup S.G] in
abbrev fixedPts := ↥(Coeff.fixedPoints (fun g : Q.H => C.act g.val))
abbrev fixedAll := ↥(Coeff.fixedPoints Q.W.act)

lemma fixed_all (x : Q.fixedAll) (g : S.G) (i : Cube n) :
    C.act g (x.val (i+Q.π g)) = x.val i := congrFun (x.property g) i

def eval : Q.fixedAll →+ Q.fixedPts where
  toFun x := ⟨x.val 0,fun g => by
    have h := Q.fixed_all x g.val 0
    rw [show Q.π g.val = 0 from g.property,zero_add] at h
    exact h⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def sectionPt (p : Q.fixedPts) : Q.fixedAll :=
  ⟨fun i => C.act (Q.lift i)⁻¹ p.val,fun g => by
    funext i
    change C.act g (C.act (Q.lift (i+Q.π g))⁻¹ p.val) = _
    have h : C.act (Q.link i g).val p.val = p.val := p.property _
    simp only [link,Q.act_mul] at h
    exact (Q.cancel (Q.lift i) _).symm.trans (congrArg (C.act (Q.lift i)⁻¹) h)⟩

def pointsEquiv : Q.fixedAll ≃+ Q.fixedPts where
  toFun := Q.eval
  invFun := Q.sectionPt
  map_add' := Q.eval.map_add
  left_inv x := by
    apply Subtype.ext
    funext i
    change C.act (Q.lift i)⁻¹ (x.val 0) = x.val i
    have h := Q.fixed_all x (Q.lift i) 0
    rw [Q.proj,zero_add] at h
    rw [← h,Q.cancel]
  right_inv p := by
    apply Subtype.ext
    change C.act (Q.lift 0)⁻¹ p.val = p.val
    rw [Q.lift_zero,inv_one,Q.act_one]

end Quotient
end
end Seven.Tower.Compare
