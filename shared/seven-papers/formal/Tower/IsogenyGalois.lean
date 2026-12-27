import Tower.IsogenyEmbeddings
import Tower.DualSigns

namespace Seven.Tower.Isogeny
open Seven.Descent Seven.Descent.Global Seven.Tower.Dual Primes.Data
noncomputable section

def preimageIndex {A : Type} [Field A] [Algebra ℚ A]
    (e : PairIndex ≃ (A →ₐ[ℚ] L)) (g : Absolute) : PairIndex → PairIndex :=
  fun i => e.symm (g.symm.toAlgHom.comp (e i))

theorem preimageIndex_apply {A : Type} [Field A] [Algebra ℚ A]
    (e : PairIndex ≃ (A →ₐ[ℚ] L)) (g : Absolute) (i : PairIndex) (x : A) :
    e (preimageIndex e g i) x = g.symm (e i x) := by
  unfold preimageIndex
  rw [Equiv.apply_symm_apply]
  rfl

theorem preimageIndex_inj {A : Type} [Field A] [Algebra ℚ A]
    (e : PairIndex ≃ (A →ₐ[ℚ] L)) (g : Absolute) :
    Function.Injective (preimageIndex e g) := by
  intro i j h
  apply e.injective
  ext x
  apply g.symm.injective
  rw [← preimageIndex_apply e g i,← preimageIndex_apply e g j,h]

open Classical in
def swapsPairs (g : Absolute) : Bool := decide (g.symm pairRoot ≠ pairRoot)

theorem swapsPairs_action (g : Absolute) :
    g.symm pairRoot = if swapsPairs g then -pairRoot else pairRoot := by
  classical
  have h : (g.symm pairRoot)^2 = pairRoot^2 := by
    rw [← map_pow,pairRoot_sq,map_ofNat]
  by_cases e : g.symm pairRoot = pairRoot
  · simp [swapsPairs,e]
  · simp [swapsPairs,e,(sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left e]

theorem index_block (a : Side) (g : Absolute) (i : PairIndex) :
    (preimageIndex (labels a) g i).1 = (i.1 ^^ swapsPairs g) := by
  have h := preimageIndex_apply (labels a) g i (rad a)
  change embedding a (preimageIndex (labels a) g i) (rad a) = g.symm (embedding a i (rad a)) at h
  rw [embedding_rad,embedding_rad] at h
  obtain ⟨p,q⟩ := i
  generalize hk : preimageIndex (labels a) g (p,q) = k at h ⊢
  obtain ⟨r,t⟩ := k
  cases p <;> cases r <;> cases hb : swapsPairs g <;>
    simp_all [swapsPairs_action, Bool.xor, pairRoot_ne_neg,Ne.symm pairRoot_ne_neg]

theorem index_row (a : Side) (g : Absolute) (p : Bool) :
    (preimageIndex (labels a) g (p,false),preimageIndex (labels a) g (p,true)) =
      ((p ^^ swapsPairs g,false),(p ^^ swapsPairs g,true)) ∨
    (preimageIndex (labels a) g (p,false),preimageIndex (labels a) g (p,true)) =
      ((p ^^ swapsPairs g,true),(p ^^ swapsPairs g,false)) := by
  let i := preimageIndex (labels a) g (p,false)
  let j := preimageIndex (labels a) g (p,true)
  have hi : i.1 = (p ^^ swapsPairs g) := index_block a g (p,false)
  have hj : j.1 = (p ^^ swapsPairs g) := index_block a g (p,true)
  have hn : i ≠ j := fun e => Bool.false_ne_true
    (congrArg Prod.snd (preimageIndex_inj (labels a) g e))
  change (i,j) = _ ∨ (i,j) = _
  rcases i with ⟨r,s⟩
  rcases j with ⟨t,u⟩
  change r = (p ^^ swapsPairs g) at hi
  change t = (p ^^ swapsPairs g) at hj
  subst r t
  cases s <;> cases u <;> simp_all

def readSign (s : Signs) : PairIndex → Bit
  | (false,false) => s.1.1
  | (false,true) => s.1.2
  | (true,false) => s.2.1
  | (true,true) => s.2.2

def fromSigns (f : PairIndex → Bit) : Signs :=
  ((f (false,false),f (false,true)),(f (true,false),f (true,true)))

theorem read_from (f : PairIndex → Bit) (i : PairIndex) :
    readSign (fromSigns f) i = f i := by
  obtain ⟨p,q⟩ := i
  cases p <;> cases q <;> rfl

def permute {A : Type} [Field A] [Algebra ℚ A]
    (e : PairIndex ≃ (A →ₐ[ℚ] L)) (g : Absolute) (s : Signs) : Signs :=
  fromSigns (fun i => readSign s (preimageIndex e g i))

theorem sums_permute (a : Side) (g : Absolute) (s : Signs) :
    sums (permute (labels a) g s) = switch (swapsPairs g) (sums s) := by
  obtain h0 := index_row a g false
  obtain h1 := index_row a g true
  change ((readSign s (preimageIndex (labels a) g (false,false)) +
        readSign s (preimageIndex (labels a) g (false,true))),
      (readSign s (preimageIndex (labels a) g (true,false)) +
        readSign s (preimageIndex (labels a) g (true,true)))) = _
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    obtain ⟨h00,h01⟩ := Prod.mk.inj h0 <;> obtain ⟨h10,h11⟩ := Prod.mk.inj h1 <;>
    rw [h00,h01,h10,h11] <;>
    cases swapsPairs g <;> simp [switch,sums,readSign,add_comm]

theorem diag_permute (a : Side) (g : Absolute) (s : Pair) :
    permute (labels a) g (diag s) = diag (switch (swapsPairs g) s) := by
  have h (i : PairIndex) :
      readSign (diag s) i = if i.1 then s.2 else s.1 := by
    obtain ⟨p,q⟩ := i
    cases p <;> cases q <;> rfl
  unfold permute fromSigns
  simp only [h,index_block]
  cases swapsPairs g <;> rfl

theorem has_block_swap : ∃ g : Absolute, swapsPairs g = true := by
  classical
  obtain ⟨g,hg⟩ := exists_exchange
  refine ⟨g⁻¹,?_⟩
  change decide ((g⁻¹).symm pairRoot ≠ pairRoot) = true
  change decide (g pairRoot ≠ pairRoot) = true
  apply decide_eq_true
  rw [hg]
  exact Ne.symm pairRoot_ne_neg

theorem dup_iff : ∀ s : Signs, sums s = 0 ↔ ∃ p, s = diag p := by decide +kernel

theorem geometric_gal (f : Signs →+ Signs)
    (ker : ∀ s, f s = 0 ↔ sums s = 0) (im : ∀ s, sums (f s) = 0)
    (eqv : ∀ g s, f (permute (labels .B) g s) = permute (labels .J) g (f s)) :
    f i2 = (f i1).swap := by
  obtain ⟨g,hg⟩ := has_block_swap
  have hs : sums (permute (labels .B) g i1) = sums i2 := by
    rw [sums_permute,hg]
    decide +kernel
  have hf : f (permute (labels .B) g i1) = f i2 := by
    rw [← sub_eq_zero,← map_sub,ker,map_sub,hs,sub_self]
  obtain ⟨p,hp⟩ := (dup_iff _).mp (im i1)
  rw [← hf,eqv,hp,diag_permute,hg]
  rfl

end
end Seven.Tower.Isogeny
