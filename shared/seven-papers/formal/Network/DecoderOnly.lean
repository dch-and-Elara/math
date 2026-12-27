import Network.DiscreteRates
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Network

open Set Filter
open scoped _root_.Topology

variable {s : ℕ}

abbrev SideInfo (s : ℕ) := Fin s → Finset (Fin s)

/-- A single central broadcast and each receiver's own authorized raw side groups. -/
structure IndexCode (S : SideInfo s) (d b : ℕ) (A W : Type) where
  send : (Fin s → Fin d → A) → Fin b → W
  decode : (i : Fin s) → (Fin b → W) × ((j : S i) → Fin d → A) → Fin d → A

def IndexExact {S : SideInfo s} {d b : ℕ} {A W : Type} (K : Set A)
    (f : IndexCode S d b A W) : Prop :=
  ∀ x : Fin s → Fin d → A, (∀ i k, x i k ∈ K) →
    ∀ i, f.decode i (f.send x, fun j => x j) = x i

abbrev IndexBinary (S : SideInfo s) (d b : ℕ) := IndexCode S d b (Fin 2) (Fin 2)

def IndexBinaryRates (S : SideInfo s) : Set ℝ :=
  {r | ∃ (d b : ℕ) (_ : 0 < d) (f : IndexBinary S d b), IndexExact univ f ∧ r = (b : ℝ)/d}

def IndexBinaryRegion (S : SideInfo s) : Set ℝ := closure (IndexBinaryRates S)

theorem index_recode {S : SideInfo s} {d b d' b' p q p' q' : ℕ} [NeZero p'] [NeZero q]
    (f : IndexCode S d b (Fin p) (Fin q)) (hf : IndexExact univ f)
    (ha : p'^d' ≤ p^d) (hw : q^b ≤ q'^b') :
    ∃ g : IndexCode S d' b' (Fin p') (Fin q'), IndexExact univ g := by
  classical
  obtain ⟨A⟩ : Nonempty (Digits p' d' ↪ Digits p d) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [digits_card] using ha)
  obtain ⟨W⟩ : Nonempty (Digits q b ↪ Digits q' b') :=
    Function.Embedding.nonempty_of_card_le (by simpa only [digits_card] using hw)
  refine ⟨⟨fun x => W (f.send fun i => A (x i)), fun i z =>
    Function.invFun A (f.decode i (Function.invFun W z.1, fun j => A (z.2 j)))⟩, ?_⟩
  intro x _ i
  change Function.invFun A
    (f.decode i (Function.invFun W (W (f.send fun i => A (x i))), fun j => A (x j))) = x i
  rw [Function.leftInverse_invFun W.injective, hf (fun i => A (x i)) (fun _ _ => trivial) i,
    Function.leftInverse_invFun A.injective]

theorem index_parallel {S : SideInfo s} {d b : ℕ} {A W : Type} {K : Set A}
    (f : IndexCode S d b A W) (hf : IndexExact K f) (k : ℕ) :
    ∃ g : IndexCode S (k*d) (k*b) A W, IndexExact K g := by
  let part (x : Fin s → Fin (k*d) → A) (j : Fin k) (i : Fin s) (l : Fin d) :=
    x i (finProdFinEquiv (j,l))
  let g : IndexCode S (k*d) (k*b) A W :=
    ⟨fun x l => let (j,t) := finProdFinEquiv.symm l; f.send (part x j) t,
      fun i z l => let (j,t) := finProdFinEquiv.symm l
                   f.decode i (fun u => z.1 (finProdFinEquiv (j,u)),
                     fun a u => z.2 a (finProdFinEquiv (j,u))) t⟩
  refine ⟨g, fun x hx i => ?_⟩
  funext l
  obtain ⟨⟨j,t⟩, rfl⟩ := finProdFinEquiv.surjective l
  change g.decode i (g.send x, fun a => x a) (finProdFinEquiv (j,t)) = _
  simp only [g, Equiv.symm_apply_apply]
  exact congrFun (hf (part x j) (fun a u => hx a _) i) t

def EncoderBound {S : SideInfo s} {d b : ℕ}
    (f : IndexCode S d b ℝ ℝ) (R : ℝ) : Prop :=
  ∀ x : Fin s → Block d, (∀ i k, x i k ∈ Icc (0 : ℝ) 1) → ∀ k, |f.send x k| ≤ R

def DecoderGains {S : SideInfo s} {d b : ℕ}
    (f : IndexCode S d b ℝ ℝ) (L : NNReal) : Prop :=
  ∀ i, LipschitzWith L (f.decode i)

set_option maxHeartbeats 1000000 in
/-- Finite-resolution interval converse. The central sender is an arbitrary function;
    only its reached range and actual decoder gains enter the wire budget. -/
theorem decoder_only_quantize {S : SideInfo s} {d b p : ℕ} [NeZero p]
    (f : IndexCode S d b ℝ ℝ) (hf : IndexExact (Icc 0 1) f)
    {R : ℝ} (hb : EncoderBound f R)
    {L : NNReal} (hL : DecoderGains f L) :
    let r : ℝ := 1/p
    let η := r/(4*((L : ℝ)+1))
    let m := ⌈R/η⌉₊
    ∃ g : IndexCode S d b (Fin p) (Fin (2*m+1)), IndexExact univ g := by
  let r : ℝ := 1/p
  let η := r/(4*((L : ℝ)+1))
  let m := ⌈R/η⌉₊
  change ∃ g : IndexCode S d b (Fin p) (Fin (2*m+1)), IndexExact univ g
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hr : 0 < r := by dsimp [r]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  let a (i : Fin p) : ℝ := (i : ℝ)/p
  have ha (i : Fin p) : a i ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_iff₀ hp).mpr
      (by simpa only [one_mul] using (show (i.val : ℝ) ≤ p by exact_mod_cast i.isLt.le))⟩
  have hsep (i j : Fin p) (h : i ≠ j) : r ≤ dist (a i) (a j) := by
    have hne : i.val ≠ j.val := fun hh => h (Fin.ext hh)
    have habs : (1 : ℝ) ≤ |(i : ℝ)-(j : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hh : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hh : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonneg (by linarith)]
        linarith
    change 1/(p : ℝ) ≤ dist ((i : ℝ)/p) ((j : ℝ)/p)
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right habs hp.le
  let g : IndexCode S d b (Fin p) (Fin (2*m+1)) :=
    ⟨fun x k => gridLabel m 0 η (f.send (fun i l => a (x i l)) k),
      fun i z k => closestLabel a r (f.decode i
        (fun l => gridValue 0 η (z.1 l), fun j t => a (z.2 j t)) k)⟩
  refine ⟨g, fun x _ i => ?_⟩
  let raw (i : Fin s) (k : Fin d) := a (x i k)
  let w := f.send raw
  let w' (k : Fin b) := gridValue (m := m) 0 η (gridLabel m 0 η (w k))
  have hbudget : R ≤ η*m := by rw [mul_comm]; exact (div_le_iff₀ hη).mp (Nat.le_ceil _)
  have hw : dist w' w ≤ η := by
    apply (dist_pi_le_iff hη.le).2
    intro k
    have hk : dist (w k) 0 ≤ η*m := by
      rw [Real.dist_eq, sub_zero]
      exact (hb raw (fun i l => ha (x i l)) k).trans hbudget
    change dist (gridValue 0 η (gridLabel m 0 η (w k))) (w k) ≤ η
    rw [gridLabel_value m 0 (w k) hη hk]
    exact gridRound_error 0 (w k) hη
  let side := fun j : S i => raw j
  have hd : dist (f.decode i (w',side)) (f.decode i (w,side)) ≤ (L : ℝ)*η :=
    ((hL i).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hw) L.coe_nonneg)
  have hgain : (L : ℝ)*η < r/2 := by
    have hq : 0 < 4*((L : ℝ)+1) := by positivity
    dsimp [η]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hq).mpr
    nlinarith [mul_nonneg (L : NNReal).coe_nonneg hr.le]
  have hex : f.decode i (w,side) = raw i := hf raw (fun i l => ha (x i l)) i
  funext k
  apply closestLabel_correct a hsep
  change dist (f.decode i (w',side) k) (raw i k) < r/2
  rw [← hex]
  exact ((dist_le_pi_dist _ _ k).trans hd).trans_lt hgain

#print axioms Network.decoder_only_quantize

/-- Exact interval codes with bounded broadcasts and Lipschitz receivers have
    a width ratio in the closed binary zero-error rate set. -/
theorem decoder_only_exact_converse {S : SideInfo s} {d b : ℕ} (hd : 0 < d)
    (f : IndexCode S d b ℝ ℝ) (hf : IndexExact (Icc 0 1) f)
    {R : ℝ} (hR : 0 ≤ R) (hb : EncoderBound f R) {L : NNReal} (hL : DecoderGains f L) :
    (b : ℝ)/d ∈ IndexBinaryRegion S := by
  let C := 8*R*((L : ℝ)+1)+3
  have hC₀ : 0 ≤ 8*R*((L : ℝ)+1) := by positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith
  let c := ⌈Real.logb 2 C⌉₊
  have hpow : C ≤ (2 : ℝ)^c := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (zero_lt_one.trans_le hC)).mp (Nat.le_ceil _)
  let k (j : ℕ) := j+1
  let cost (j : ℕ) := ((b : ℝ)*((k j : ℝ)+c))/((d : ℝ)*(k j : ℝ))
  have hcost (j : ℕ) : cost j ∈ IndexBinaryRates S := by
    let p := 2^k j
    have hp : 0 < p := Nat.pow_pos (by norm_num)
    let : NeZero p := ⟨hp.ne'⟩
    obtain ⟨g,hg⟩ := decoder_only_quantize (p := p) f hf hb hL
    let r : ℝ := 1/p
    let η := r/(4*((L : ℝ)+1))
    let m := ⌈R/η⌉₊
    have hη : 0 < η := by dsimp [η,r]; positivity
    have hq : 0 < 2*m+1 := by omega
    let : NeZero (2*m+1) := ⟨hq.ne'⟩
    have he : R/η = (4*R*((L : ℝ)+1))*(p : ℝ) := by
      dsimp [η,r]
      field_simp
    have hbudget : (↑(2*m+1) : ℝ) ≤ C * p := by
      have hm := Nat.ceil_lt_add_one (by positivity : 0 ≤ R/η)
      rw [he] at hm
      have hple : (1 : ℝ) ≤ p := by exact_mod_cast hp
      push_cast
      change 2*(m : ℝ)+1 ≤ _
      dsimp [m, C]
      rw [he]
      linarith
    have hs : 2^(k j*d) ≤ p^d := by simp [p, pow_mul]
    have hwire (j' : ℕ) (hp' : p = 2^j') : 2*m+1 ≤ 2^(j'+c) := by
      have h := hbudget.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg p))
      have h' : (↑(2*m+1) : ℝ) ≤ (2 : ℝ)^(j'+c) := by
        have hpcast : (p : ℝ) = (2 : ℝ)^j' := by rw [hp']; push_cast; rfl
        rw [pow_add, ← hpcast, mul_comm (p : ℝ)]
        exact h
      exact_mod_cast h'
    have hw : (2*m+1)^b ≤ 2^((k j+c)*b) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (hwire (k j) rfl) b
    obtain ⟨F,hF⟩ := index_recode (p' := 2) (q' := 2) g hg hs hw
    refine ⟨k j*d, (k j+c)*b, Nat.mul_pos (Nat.succ_pos _) hd, F, hF, ?_⟩
    dsimp [cost]
    push_cast
    rw [mul_comm (k j : ℝ), mul_comm ((k j : ℝ)+c)]
  have hk : Tendsto (fun j : ℕ => (k j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto cost atTop (𝓝 ((b : ℝ)/d)) := by
    have hc : Tendsto (fun j => (c : ℝ)/(k j : ℝ)) atTop (𝓝 0) := hk.const_div_atTop _
    have ht : Tendsto (fun j => (b : ℝ)/d * (1+(c : ℝ)/(k j : ℝ))) atTop (𝓝 ((b : ℝ)/d)) :=
      by simpa using (hc.const_add 1).const_mul ((b : ℝ)/d)
    apply ht.congr
    intro j
    have hk₀ : (k j : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    dsimp [cost]
    field_simp [hk₀, show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne']
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hcost)

#print axioms Network.decoder_only_exact_converse

end Network
