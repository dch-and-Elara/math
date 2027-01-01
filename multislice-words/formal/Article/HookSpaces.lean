import Article.Levels

namespace Multislice.Hook
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1460000
variable {n d : ℕ}

variable (R : Type) [Ring R]

def indicator (σ : Sn n) (T : Finset (Fin n)) (τ : Sn n) : R :=
  if Cylinder σ T τ then 1 else 0

def rows (n d : ℕ) : Submodule R (Sn n → R) :=
  Submodule.span R {f | ∃ σ T, T.card ≤ d ∧ f=indicator R (n:=n) σ T}

def checks (n d : ℕ) : Submodule R (Sn n → R) where
  carrier := {f | ∀ c : Fin n → ℕ, (univ.image c).card < n-d → ∀ σ : Sn n,
    ∑ τ : young c, (Perm.sign τ.val:ℤ) • f (σ*τ.val) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g a b c l σ
    simp only [Pi.add_apply,smul_add,sum_add_distrib,a c l σ,b c l σ,zero_add]
  smul_mem' := by
    intro r f h c l σ
    simp only [Pi.smul_apply,smul_comm _ r,←Finset.smul_sum,h c l σ,smul_zero]

theorem generator (σ : Sn n) {T : Finset (Fin n)} (e : T.card ≤ d) :
    indicator R σ T ∈ rows R n d := Submodule.subset_span ⟨σ,T,e,rfl⟩

theorem correct : rows R n d ≤ checks R n d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,T,small,rfl⟩ c h σ
  have l : ((univ \ T).image c).card < (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ T),card_univ,Fintype.card_fin]
    exact (card_le_card (image_mono c (sdiff_subset))).trans_lt (h.trans_le (by omega))
  obtain ⟨i,hi,j,hj,nij,e⟩ := exists_ne_map_eq_of_card_image_lt l
  have mem : swap i j ∈ young c := by
    intro k;rw [swap_apply_def];split_ifs <;> subst_vars <;> first | exact e | exact e.symm | rfl
  let t : young c := ⟨swap i j,mem⟩
  have tt : t*t=1 := by apply Subtype.ext; change swap i j * swap i j = (1:Sn n);ext;simp
  have nt : t≠1 := by
    intro u
    have z : swap i j = (1:Sn n) := congrArg Subtype.val u
    exact nij (by simpa using (DFunLike.congr_fun z i).symm)
  apply Finset.sum_involution (fun τ _ => τ*t)
  · intro τ _
    have eq : Cylinder x T (σ*(τ*t).val) ↔ Cylinder x T (σ*τ.val) := by
      refine forall_congr' fun k => forall_congr' fun hk => ?_
      have a : k≠i := fun w => (mem_sdiff.mp hi).2 (w ▸ hk)
      have b : k≠j := fun w => (mem_sdiff.mp hj).2 (w ▸ hk)
      change σ (τ.val (swap i j k)) = _ ↔ σ (τ.val k) = _
      rw [swap_apply_of_ne_of_ne a b]
    have p : (Perm.sign t.val:ℤ) = -1 := by
      change (Perm.sign (swap i j) : ℤ) = -1
      rw [Perm.sign_swap nij];rfl
    simp only [indicator,eq]
    rw [Subgroup.coe_mul,map_mul,Units.val_mul,p,mul_neg_one,neg_smul]
    simp
  · intro τ _ _ q;exact nt (mul_left_cancel (q.trans (mul_one _).symm))
  · intro _ _;exact mem_univ _
  intro τ _;rw [mul_assoc,tt,mul_one]

theorem forced {f : Sn n → R} (h : f ∈ checks R n d) (σ : Sn n)
    (zeros : ∀ τ, before τ σ → f τ=0) (bad : ¬Good d σ) : f σ=0 := by
  have z := h (level σ) (few bad) σ
  rw [sum_eq_single_of_mem 1 (mem_univ _) (fun τ _ ne => by
    rw [zeros _ (last_check σ τ ne),smul_zero])] at z
  simpa using z

theorem determined {f : Sn n → R} (h : f ∈ checks R n d)
    (zero : ∀ σ, Good d σ → f σ=0) : f=0 := by
  funext σ
  change f σ=0
  induction σ using wf.induction with
  | h σ ih =>
    by_cases e : Good d σ
    · exact zero _ e
    exact forced R h _ ih e

end
end Multislice.Hook
