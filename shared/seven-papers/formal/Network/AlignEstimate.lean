import Network.AlignDecoder

noncomputable section
namespace Network.Align
open MeasureTheory
variable {I B V : Type} [Fintype I] [Fintype B] {S : SideGraph V} {g : I → V}
  {c : Code S g B} {s W ε A L η K a τ : ℝ} {f : ℝ → ℝ}

private theorem combine {e u r h : Vec I → ℝ} (he : Integrable e (γ I))
    (hu : Integrable u (γ I)) (hr : Integrable r (γ I)) (hh : Integrable h (γ I))
    (d k t b m : ℝ) :
    let C := fun z => d + k*(e z/t) + b*u z + m*(r z + h z)
    Integrable C (γ I) ∧ avg C = d + k*(avg e/t) + b*avg u + m*(avg r + avg h) := by
  intro C
  have hx : Integrable (fun z => k*(e z/t)) (γ I) := (he.div_const t).const_mul k
  have hy : Integrable (fun z => b*u z) (γ I) := hu.const_mul b
  have hz : Integrable (fun z => m*(r z+h z)) (γ I) := (hr.add hh).const_mul m
  have h1 : Integrable (fun z => d+k*(e z/t)) (γ I) := (integrable_const d).add hx
  have h2 : Integrable (fun z => d+k*(e z/t)+b*u z) (γ I) := h1.add hy
  refine ⟨h2.add hz,?_⟩
  unfold avg
  dsimp only [C]
  rw [integral_add h2 hz, integral_add h1 hy, integral_add (integrable_const d) hx,
    integral_const,probReal_univ,one_smul, integral_const_mul,integral_const_mul,
    integral_const_mul,integral_div, integral_add hr hh]

def loss (W K a A L η τ ε : ℝ) :=
  W*(4*L^2*(K*η)^2) + 2*W*toll a + 4*L^2*ε + 4/A^2*(4*W) +
  (4*a/η^2)*(ε + τ^2*(2*W))

set_option maxHeartbeats 550000 in
theorem alignment (G : Chaos) (M : NormalMGF) (p : Frame c s W ε)
    (hK : 0 ≤ K) (hc : Gain c K) (hf : Inverse A L f) (hη : 0 < η) (ha : 0 < a)
    (v : V) (P : Mat I I) (hp : Orth P) (hu : (unknown S g v).comp P = P)
    (hb : hs (p.J.comp P) ≤ τ^2*(2*W*s)) :
    hs ((own g v).comp P) ≤ loss W K a A L η τ ε * s := by
  have henc : Lip (encG c) K := fun x y r hr hxy =>
    hc.enc _ _ _ hr fun i => (G.contraction _ _).trans (hxy i)
  have he := (G.transform p.t p.pos p.one _ (continuous_err c hc)).1 p.x
  have hr := (G.poincare _ _ hK henc p.t p.pos p.one p.x).2.2
  obtain ⟨ht,ht'⟩ := G.moments p.x
  obtain ⟨hi,heq⟩ := combine he ht hr (G.linear (p.J.comp P))
    (size I * (4*L^2*(K*η)^2) + 2*size B*toll a) (4*L^2) (p.t^2) (4/A^2) (4*a/η^2)
  have hx := predict M hp (D := own g v) (mask_bound _) ha (guess p v f η)
    (cont_guess p v G hc hf) G (C := expense p P K L A η a) hi
    (local_price p v hc hf hη ha hu)
  refine hx.trans (heq.trans_le ?_)
  rw [ht']
  have hm : sq p.x + 3 * size I ≤ 4*W*s := by linarith only [p.energy,p.input]
  have hh := add_le_add (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right p.input (show 0 ≤ 4*L^2*(K*η)^2 by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.output
        (show (0:ℝ) ≤ 2 by norm_num)) (toll_pos ha).le))
    (mul_le_mul_of_nonneg_left p.accurate (show 0 ≤ 4*L^2 by positivity)))
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ 4/A^2 by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add p.small hb) (show 0 ≤ 4*a/η^2 by positivity))
  apply hh.trans
  unfold loss
  exact le_of_eq (by ring)

#print axioms alignment
end Network.Align