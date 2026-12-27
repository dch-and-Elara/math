import Tower.DetectPoints

namespace Seven.Tower.Primes.Data
open Seven.Radicals Seven.Tower.Height Seven.Descent.Global
noncomputable section
attribute [local instance] normNumberField

abbrev Original := Seven.Descent.Global.K .J
abbrev EmbeddingQ := Original →ₐ[ℚ] L
def originalEmbedding : EmbeddingQ := IsAlgClosed.lift
def modelPoint (e : EmbeddingQ) := e (Seven.Descent.Global.root .J)

theorem model_satisfied (e : EmbeddingQ) : originalModel (modelPoint e) = 0 := by
  simpa [originalModel,modelPoint,map_ofNat] using congrArg e rootJ

variable (F : Data) (n : ℕ) (e : EmbeddingQ)
abbrev At := F.RootField n (modelPoint e)

def embed : Original →+* F.At n e :=
  e.toRingHom.codRestrict (F.At n e) (by
    intro x
    let U := (F.At n e).restrictScalars ℚ
    have h : IntermediateField.adjoin ℚ ({Seven.Descent.Global.root .J} : Set Original) ≤
        U.comap e := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      change modelPoint e ∈ U
      unfold U At
      rw [F.root_eq_ext n _ (model_satisfied e)]
      exact Seven.Radicals.root _ _
    rw [generates] at h
    exact h (show x ∈ (⊤ : IntermediateField ℚ Original) from trivial))

theorem embed_apply (x : Original) : (F.embed n e x).val = e x := rfl

def old (v : V) : Original :=
  algebraMap ℚ Original (label (selected v.1) (selected v.2.1) false false) *
    (if selected v.2.2 then 2 - (Seven.Descent.Global.root .J)^2 else 1)

theorem old_val (v : V) : (F.embed n e (old v)).val = rep (modelPoint e) v := by
  rw [embed_apply]
  simp [old,rep,modelPoint,apply_ite e,map_ofNat]

theorem root_nonzero (h : originalModel (modelPoint e) = 0) :
    F.alpha n (modelPoint e) ≠ 0 := by
  intro he
  have he' : theta (modelPoint e) = 0 := congrArg Subtype.val he
  have hq := model_change _ h
  rw [he'] at hq
  norm_num [quartic] at hq

theorem old_ne (v : V) : old v ≠ 0 := by
  unfold old
  apply mul_ne_zero
  · apply (map_ne_zero_iff _ (algebraMap ℚ Original).injective).mpr
    cases selected v.1 <;> cases selected v.2.1 <;> norm_num [label]
  · split
    · decide +kernel
    · exact one_ne_zero

theorem class_test (v : V) (hc :
    sqMap (F.embed n e) (cl (old v)) = 1 ∨
    sqMap (F.embed n e) (cl (old v)) = cl (F.twistedRoot n (modelPoint e) 1)) :
    ∃ y ∈ Seven.Radicals.ext (F.K n) (modelPoint e), y^2 = rep (modelPoint e) v ∨
      y^2 = rep (modelPoint e) v * (-theta (modelPoint e)) := by
  rw [sqMap_cl] at hc
  have hz := model_satisfied e
  rw [← F.root_eq_ext n _ hz]
  rcases hc with h|h
  · obtain ⟨y,hy⟩ := (cl_eq _).mp h
    exact ⟨y.val,y.property,.inl (by rw [← F.old_val n e v,hy,sq];rfl)⟩
  · have hn : F.twistedRoot n (modelPoint e) 1 ≠ 0 := by
      simp [twistedRoot, F.root_nonzero n e hz]
    have hh := (sq_eq _ _).mpr h
    rw [← cl_mul ((map_ne_zero_iff _ (F.embed n e).injective).mpr (old_ne v)) hn,cl_eq] at hh
    obtain ⟨y,hy⟩ := hh
    have he : (F.twistedRoot n (modelPoint e) 1).val = -theta (modelPoint e) := by
      rw [twistedRoot,map_neg,map_one,neg_one_mul];rfl
    refine ⟨y.val,y.property,.inr ?_⟩
    rw [← F.old_val n e v,← he,sq]
    exact (congrArg Subtype.val hy).symm

end
#print axioms class_test
end Seven.Tower.Primes.Data