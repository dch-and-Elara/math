import Mumford.Scalars
import Tower.PairingCochains

/-! Nonvanishing of the finite supports in the four pairing calculations. -/
namespace Seven.Tower.Pairing
open Seven.Mumford Polynomial
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def halfSupports (P : ScalarInput) (q : List BPoly) : List QPoly :=
  [BPoly.M, P.wConstant, P.h0,
    QPoly.sub (QPoly.pow P.wLinear 2) (QPoly.scale 4 P.wConstant)] ++
    (BPoly.lift P.P.U :: BPoly.lift f :: q).map (BPoly.quadNorm P.wLinear P.wConstant)

def support19 : List QPoly :=
  halfSupports input19 [BPoly.lift P2.U, BPoly.lift P3.U] ++ [normL,scalarC19]

def support1027 : List QPoly :=
  halfSupports input1027 [BPoly.lift P4.U] ++ [scalarC1027]

private def supportProduct (D : QPoly) : List QPoly → QPoly
  | [] => [1]
  | x :: xs => QPoly.remainder D (QPoly.mul x (supportProduct D xs))

private theorem support_sound {K : Type*} [Field K] [Algebra ℚ K] (m : K)
    {D inv : QPoly} {ps : List QPoly} (hm : QPoly.eval m D = 0)
    (hc : ModEq D (QPoly.mul (supportProduct D ps) inv) [1]) :
    ∀ p ∈ ps, QPoly.eval m p ≠ 0 := by
  have hp := hc.sound m hm
  simp only [QPoly.eval_mul, QPoly.eval_singleton, map_one] at hp
  have prod_ne := left_ne_zero_of_mul (hp.trans_ne one_ne_zero)
  clear hc hp
  induction ps with
  | nil => simp
  | cons x xs ih =>
    simp only [supportProduct, QPoly.eval_remainder _ _ _ hm, QPoly.eval_mul] at prod_ne
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact left_ne_zero_of_mul prod_ne
    · exact ih (right_ne_zero_of_mul prod_ne) p h

-- Inverses of the support products in the two rational slope algebras.
-- The certificates below are checked by rational reduction in Lean.
private def inverse19 : QPoly := [
    164458920504669925729526036723753798309395424784607341621817628695269969766983152286098716895621/402888825792157782446346645311409212426633988104632950734352676662308366329836769946883370626795282957912519743467683840000,
    -17658796348864169137715613058306410344929677597959265647637448998013157117613389905413009507561751/3021666193441183368347599839835569093199754910784747130507645074967312747473775774601625279700964622184343898076007628800000,
    -3251151330529330238656593561747865719460528319341392673911456213856157537862204327330160140125395123/143529144188456209996510992392189531926988358262275488699113141060947355505004349293577200785795819553756335158610362368000000,
    -30078259231141357877927890328260151359639981168119389515136929686709518214412014432646607141881729/885982371533680308620438224643145258808570112730095609253784821363872564845705859836896301146887775023187254065496064000000,
    24525628151047910195655748724139838068487627209703456604787434269012604194253196531332369697100407847/1136272391491944995805712023104833794421991169576347618867979033399166564414617765240819506220883571467237653338998702080000000,
    -9028925953864056391644879992924615032895178927614700020699083303436584448240244008170448432128872617/4734468297883104149190466762936807476758296539901448411949912639163194018394240688503414609253681547780156888912494592000000000,
    894230376655359946700744080363520261092905865251687806539961876516285449879586180917517672380731203/13228661420555732181561598308205785596824652096783458798095344138838336227866260747288952584679404324679850130784911360000000000,
    166266541334411326912345667618526015825715216693631215242779411810373978230802014154671185186566359/187406036791206205905455976032915295955015904704432332973017375300209763228105360586593494949624894599631210186119577600000000000]
private def inverse1027 : QPoly := [
    1259510103392664151817173981871725485939499847357/2337160709946805221844241362123388350470003545027726260091241529350291456,
    -2781209894691638998847845225346585982048899834211119/5651254596651375026419375613614353031436468571877042096900622017969004740608,
    3763465243551070482801661479581160472096273569594311/21778005518802859857908813340269945828462488642843235397812153142417140219904,
    -286041343136958000565560020357601206573294059665793/8080526934578436689359831194127310216895584021326449333124871301711337095168,
    -3727860905348273251215545339346330552128860855673165/2411588371808631216402278509713995026953504297920315878752600479599627937513472,
    33530138642563082198194300279840230708172123483106201/20900432555674803875486413750854623566930370581976070949189204156530108791783424,
    31452136427527542442093350961774295731175325159012199/366918704866291001369650374737225613730555394661357689996877139636861909900197888,
    25842693548023180215253134437082024471872746921439/6272114613098991476404279910038044679154793071134319487126104951057468545302528]

theorem support19_at_root {K : Type*} [Field K] [Algebra ℚ K] (m : K)
    (hm : QPoly.eval m octic19 = 0) :
    ∀ p ∈ support19, QPoly.eval m p ≠ 0 :=
  support_sound m hm (inv := inverse19) (by decide +kernel)

theorem support1027_at_root {K : Type*} [Field K] [Algebra ℚ K] (m : K)
    (hm : QPoly.eval m octic1027 = 0) :
    ∀ p ∈ support1027, QPoly.eval m p ≠ 0 :=
  support_sound m hm (inv := inverse1027) (by decide +kernel)

/-- Every possible base change of a half chart has disjoint unramified finite support. -/
theorem half_chart_of_support {K : Type*} [Field K] [Algebra ℚ K]
    (P : ScalarInput) (m : K) (q : List BPoly)
    (h : ∀ p ∈ halfSupports P q, QPoly.eval m p ≠ 0) :
    m ≠ 0 ∧ QPoly.eval m P.wConstant ≠ 0 ∧ QPoly.eval m P.h0 ≠ 0 ∧
    (QPoly.eval m P.wLinear)^2 - 4*QPoly.eval m P.wConstant ≠ 0 ∧
    ∀ g ∈ BPoly.lift P.P.U :: BPoly.lift f :: q,
      (quadratic (QPoly.eval m P.wLinear) (QPoly.eval m P.wConstant)).resultant
        (BPoly.specialize m g) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using h BPoly.M (by simp [halfSupports])
  · exact h _ (by simp [halfSupports])
  · exact h _ (by simp [halfSupports])
  · simpa only [QPoly.eval_sub, QPoly.eval_pow, QPoly.eval_scale, map_ofNat] using
      h _ (by simp [halfSupports] :
        QPoly.sub (QPoly.pow P.wLinear 2) (QPoly.scale 4 P.wConstant) ∈ halfSupports P q)
  · intro g hg
    rw [← BPoly.eval_quadNorm_resultant]
    exact h _ (List.mem_append_right _ (List.mem_map_of_mem hg))

section Curve
variable {K : Type*} [Field K] [Algebra ℚ K]

def curvePoint (d : ℚ) (x y : K) : Prop := y^2 = algebraMap ℚ K d * QPoly.eval x f

/-- The graph of a twisted Mumford pair lies on the target affine curve. -/
theorem transported_point {P : MumfordPair} {L : QPoly} (h : CurveIdentity P L)
    {d : ℚ} {ell x : K} (he : -(algebraMap ℚ K P.A) * ell^2 = algebraMap ℚ K d)
    (hx : QPoly.eval x P.U = 0) :
    curvePoint d x (ell * QPoly.eval x P.V) := by
  have ev := congrArg (Polynomial.aeval x) h
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_polynomial, hx, zero_mul] at ev
  unfold curvePoint
  rw [mul_pow, eq_neg_of_add_eq_zero_left ev, ← he]
  ring

/-- The two graph functions multiply to the divisor polynomial on the curve.
The exponents one and two are inherited from the actual half polynomial. -/
theorem half_graph_product {P : ScalarInput} {d : ℚ} {ell m x y : K}
    (he : -(algebraMap ℚ K P.P.A) * ell^2 = algebraMap ℚ K d)
    (hy : curvePoint d x y)
    (hhalf : BPoly.eval m x P.h ^ 2 + algebraMap ℚ K P.P.A * QPoly.eval x f =
      m^2 * QPoly.eval x P.P.U * BPoly.eval m x (wExpression P.wLinear P.wConstant)^2) :
    (y - ell * BPoly.eval m x P.h) * (y + ell * BPoly.eval m x P.h) =
      -ell^2 * m^2 * QPoly.eval x P.P.U * BPoly.eval m x (wExpression P.wLinear P.wConstant)^2 := by
  unfold curvePoint at hy
  rw [← he] at hy
  linear_combination hy - ell^2 * hhalf

end Curve

/-- Cross evaluation of the two corrected degree-zero supports. -/
def crossEval (P Q : MumfordPair) : ℚ :=
  QPoly.eval (0 : ℚ) (BPoly.quadNorm [P.U[1]!] [P.U[0]!] (BPoly.lift Q.U)) /
    P.U[0]!^2

/-- Direct reciprocity check: exchange the two supports but keep the base correction
at the zero of the first quadratic. -/
theorem cross_evaluations :
    crossEval P1 P2 = -108 ∧ crossEval P1 P3 = 713728/81 ∧ crossEval P2 P4 = 1024/9 ∧
    crossEval P2 P1 * P2.U[0]!^2 = crossEval P1 P2 * P1.U[0]!^2 ∧
    crossEval P3 P1 * P3.U[0]!^2 = crossEval P1 P3 * P1.U[0]!^2 ∧
    crossEval P4 P2 * P4.U[0]!^2 = crossEval P2 P4 * P2.U[0]!^2 := by
  decide +kernel

/-- The common multiplier of the positive radicands cancels in both norm coefficients
after the quadratic generator is scaled by that multiplier. -/
theorem scale_norm_coefficients {K : Type*} [Field K] (s a b N M J D ω : K) (hs : s ≠ 0) :
    ((s*b)*N + (s*a)*M)/(s*D) - (s*ω)*J/(s*D) =
        (b*N+a*M)/D - ω*J/D := by
  rw [show (s*b)*N+(s*a)*M = s*(b*N+a*M) by ring, mul_div_mul_left _ _ hs]
  rw [show (s*ω)*J = s*(ω*J) by ring, mul_div_mul_left _ _ hs]

#print axioms support19_at_root
#print axioms support1027_at_root
#print axioms transported_point
#print axioms half_graph_product
#print axioms cross_evaluations
end Seven.Tower.Pairing
