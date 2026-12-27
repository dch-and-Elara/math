import Affine.FullScore
import Affine.RankSymmetry

namespace Affine.FiniteAlphabet.Full

variable {B α : Type*} [DecidableEq B]

def Active (F : (B → α) → ℝ) (x : B → α) (i : B) : Prop :=
  ∃ a b, F (Function.update x i a) ≠ F (Function.update x i b)

theorem update_swap (x : B → α) (i j k : B) (a : α) :
    Function.update (x ∘ Equiv.swap j k) (Equiv.swap j k i) a =
      Function.update x i a ∘ Equiv.swap j k := by
  funext t
  by_cases h : t = Equiv.swap j k i
  · subst t; simp
  · have h' : Equiv.swap j k t ≠ i := by
      intro he
      exact h (by rw [← he]; simp)
    simp [h,h']

theorem active_swap (F : (B → α) → ℝ) (hs : ∀ j k, RankInvariant F j k)
    {i : B} {x : B → α} (h : Active F x i) (j k : B) :
    Active F (x ∘ Equiv.swap j k) (Equiv.swap j k i) := by
  obtain ⟨a,b,hab⟩ := h
  exact ⟨a,b,by rw [update_swap,update_swap,hs,hs]; exact hab⟩

/-- Transport one active line and two marked exterior ranks to any three distinct slots. -/
theorem move_active (F : (B → α) → ℝ) (hs : ∀ j k, RankInvariant F j k)
    {i p q : B} (x : B → α) (hx : Active F x i) (hp : p ≠ i) (hq : q ≠ i) (hpq : p ≠ q)
    (j l m : B) (hl : l ≠ j) (hm : m ≠ j) (hlm : l ≠ m) :
    ∃ y, Active F y j ∧ y l = x p ∧ y m = x q := by
  let e := Equiv.swap i j
  let d := Equiv.swap (e p) l
  let r := d (e q)
  let s := Equiv.swap r m
  have hpj : e p ≠ j := fun he => hp (e.injective (he.trans (Equiv.swap_apply_left i j).symm))
  have hqj : e q ≠ j := fun he => hq (e.injective (he.trans (Equiv.swap_apply_left i j).symm))
  have hdj : d j = j := Equiv.swap_apply_of_ne_of_ne hpj.symm hl.symm
  have hdl : d (e p) = l := Equiv.swap_apply_left _ _
  have hrj : r ≠ j := fun he => hqj (d.injective (he.trans hdj.symm))
  have hrl : r ≠ l := fun he => hpq (e.injective (d.injective (hdl.trans he.symm)))
  have hsj : s j = j := Equiv.swap_apply_of_ne_of_ne hrj.symm hm.symm
  have hsl : s l = l := Equiv.swap_apply_of_ne_of_ne hrl.symm hlm
  have ha : Active F (((x ∘ e) ∘ d) ∘ s) (s (d (e i))) :=
    active_swap F hs (active_swap F hs (active_swap F hs hx i j) (e p) l) r m
  rw [show e i = j from Equiv.swap_apply_left _ _,hdj,hsj] at ha
  exact ⟨_,ha,by simp [hsl,d,e],by simp [s,r,d,e]⟩

variable {K : Type*} [Fintype K] [Field K]

omit [Field K] in
theorem rank_inverse_mono (O : LinearOrder K) {x y : K} (h : @LE.le _ O.toLE x y) :
    (rankList O).symm x ≤ (rankList O).symm y :=
  (@Fintype.orderIsoFinOfCardEq K O _ _ rfl).symm.monotone h

abbrev Rk (K : Type*) [Fintype K] := Fin (Fintype.card K)

/-- Native symbols in a fiber are recovered from its observed labels up to ties. -/
theorem active_equal_labels (O : B → LinearOrder K) (hap : ∀ i, TranslationAperiodic K (O i))
    (π : B → Rk K ≃ K) (D : B → B → K)
    (T : (B → Rk K) → B → Rk K) (F : (B → Rk K) → ℝ)
    (hb : BoolValued F) (hm : Monotone F)
    (hstep : ∀ i j x a, π i (T (Function.update x j a) i) =
      π i (T x i) + D i j * (rankList (O j) a - rankList (O j) (x j)))
    (hal : ∀ i j, D i j ≠ 0 → ∀ x, F (Function.update x j (T x i)) = F x)
    {i j : B} (hd : D i j ≠ 0) (x y : B → Rk K) (he : x j = y j)
    (hx : Active F x j)
    (hs : ∀ a, F (Function.update x j a) = F (Function.update y j a)) :
    T x i = T y i := by
  let σ := rankList (O j)
  let U : Set K := {z | F (Function.update x j (σ.symm z)) = 1}
  obtain ⟨a,b,hne⟩ := hx
  have hu (t) : σ t ∈ U ↔ F (Function.update x j t) = 1 := by simp [U]
  have hn : U.Nonempty := by
    rcases hb (Function.update x j a) with ha|ha
    · exact ⟨σ b,(hu b).mpr ((hb _).resolve_left (fun h => hne (ha.trans h.symm)))⟩
    · exact ⟨σ a,(hu a).mpr ha⟩
  have hp : U ≠ Set.univ := by
    intro h
    have hw (t) := (hu t).mp (show σ t ∈ U by rw [h]; trivial)
    exact hne ((hw a).trans (hw b).symm)
  have hupper (u v : K) (h : u ∈ U) (huv : @LE.le _ (O j).toLE u v) : v ∈ U := by
    have hle : Function.update x j (σ.symm u) ≤ Function.update x j (σ.symm v) := by
      intro k
      by_cases hk : k = j
      · subst k
        simp only [Function.update_self]
        exact rank_inverse_mono (O j) huv
      · simp [hk]
    change F (Function.update x j (σ.symm u)) = 1 at h
    change F (Function.update x j (σ.symm v)) = 1
    exact (hb _).resolve_left (fun hv => by linarith only [hm hle,h,hv])
  let d := (π i (T x i) - π i (T y i)) / D i j
  have htr (z : K) (hz : z ∈ U) : z + d ∈ U := by
    let u := σ.symm z
    let v := σ.symm (z+d)
    have ht : T (Function.update x j u) i = T (Function.update y j v) i := by
      apply (π i).injective
      rw [hstep,hstep,he]
      change _ + D i j * (σ u - _) = _ + D i j * (σ v - _)
      rw [show σ u = z from σ.apply_symm_apply _, show σ v = z+d from σ.apply_symm_apply _]
      unfold d
      field_simp
      ring
    have hu' := hal i j hd (Function.update x j u)
    have hv' := hal i j hd (Function.update y j v)
    rw [Function.update_idem,ht,hs] at hu'
    rw [Function.update_idem] at hv'
    change F (Function.update x j v) = 1
    rw [hs,← hv',hu']
    exact hz
  have hz := hap j U hn hp hupper d htr
  exact (π i).injective (sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hd))

end Affine.FiniteAlphabet.Full

#print axioms Affine.FiniteAlphabet.Full.move_active
#print axioms Affine.FiniteAlphabet.Full.active_equal_labels
