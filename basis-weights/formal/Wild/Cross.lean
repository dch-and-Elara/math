import Wild.Product

noncomputable section
open Module LinearMap
namespace Wild
variable {K L E : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup E] [Module K E] [Module L E] [IsScalarTower K L E]
  [FiniteDimensional K L] [FiniteDimensional K E]

set_option maxHeartbeats 800000

def relation (W : Submodule K E) (f : E → L) : Submodule K (E × L) where
  carrier := {p | p.1 ∈ W ∧ ∀ w ∈ W, p.2 • w - f w • p.1 ∈ W}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨u,a⟩ ⟨v,b⟩ ⟨hu,ha⟩ ⟨hv,hb⟩
    refine ⟨W.add_mem hu hv, fun w hw => ?_⟩
    change (a+b) • w - f w • (u+v) ∈ W
    rw [add_smul, smul_add, add_sub_add_comm]
    exact W.add_mem (ha w hw) (hb w hw)
  smul_mem' := by
    rintro c ⟨u,a⟩ ⟨hu,ha⟩
    refine ⟨W.smul_mem c hu, fun w hw => ?_⟩
    change (c • a) • w - f w • (c • u) ∈ W
    rw [smul_assoc, smul_comm (f w), ← smul_sub]
    exact W.smul_mem c (ha w hw)

def values (W : Submodule K E) (f : E → L) :=
  (relation W f).map (snd K E L)

def zeros (W : Submodule K E) (f : E → L) :=
  ((relation W f) ⊓ ker (snd K E L)).map (fst K E L)

theorem zmem {W : Submodule K E} {f : E → L} {x : E} (h : x ∈ zeros W f) :
    x ∈ W ∧ ∀ w ∈ W, f w • x ∈ W := by
  obtain ⟨⟨x,a⟩,⟨⟨hx,ha⟩,h0⟩,rfl⟩ := h
  change a = 0 at h0
  subst a
  refine ⟨hx, fun w hw => ?_⟩
  simpa using (ha w hw)

theorem reldim {W : Submodule K E} {f g : E → L}
    (h : ∀ v ∈ W, ∀ w ∈ W, g v • w - f w • v ∈ W) :
    finrank K W + finrank K (scalars L W) ≤
      finrank K (zeros W f) + finrank K (values W f) := by
  let R := relation W f
  let p := fst K E L
  let q := snd K E L
  have h1 := dimMap R p
  have h2 := dimMap R q
  have h3 := dimMap (R ⊓ ker q) p
  have h0 : R ⊓ ker q ⊓ ker p = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨x,a⟩ ⟨⟨_,ha⟩,hx⟩
    exact Prod.ext (show x = 0 from hx) (show a = 0 from ha)
  rw [h0, finrank_bot, add_zero] at h3
  have hw := Submodule.finrank_mono (show W ≤ R.map p from
    fun v hv => ⟨(v,g v),⟨hv,h v hv⟩,rfl⟩)
  have hb : finrank K (scalars L W) ≤ finrank K (R ⊓ ker p : Submodule K (E × L)) := by
    have hle : (scalars L W).toSubalgebra.toSubmodule ≤ (R ⊓ ker p).map q := by
      intro a ha
      refine ⟨(0,a),⟨⟨W.zero_mem, fun w hw => ?_⟩,rfl⟩,rfl⟩
      change a • w - f w • (0:E) ∈ W
      rw [smul_zero, sub_zero]
      exact acts (show a ∈ scalars L W from ha) hw
    exact (Submodule.finrank_mono hle).trans (by
      have := dimMap (R ⊓ ker p) q
      omega)
  change _ ≤ finrank K ((R ⊓ ker q).map p) + finrank K (R.map q)
  omega

theorem crossAux {W : Submodule K E} {f g : E → L}
    (hd : finrank K L ∣ finrank K W)
    (h : ∀ v ∈ W, ∀ w ∈ W, g v • w - f w • v ∈ W)
    (hz : finrank K (zeros W f) ≤ finrank K (zeros W g)) :
    ∀ v ∈ W, g v ∈ scalars L W := by
  have hs := reldim h
  have hprod : ∀ a ∈ values W f, ∀ x ∈ zeros W g, a • x ∈ W := by
    rintro a ⟨⟨v,b⟩,⟨hv,hb⟩,rfl⟩ x hx
    have hm := (zmem hx).2 v hv
    change b • x ∈ W
    have hh : b • x - f x • v ∈ W := hb x (zmem hx).1
    exact (W.sub_mem_iff_left ((W.sub_mem_iff_right hm).mp
      (h v hv x (zmem hx).1))).mp hh
  have hle := critical hd (fun _ hx => (zmem hx).1) hprod (by omega)
  exact fun v hv => hle ⟨(v,g v),⟨hv,h v hv⟩,rfl⟩

theorem crossed {W : Submodule K E} {f g : E → L}
    (hd : finrank K L ∣ finrank K W)
    (h : ∀ v ∈ W, ∀ w ∈ W, g v • w - f w • v ∈ W) :
    ∀ v ∈ W, g v ∈ scalars L W := by
  rcases le_total (finrank K (zeros W f)) (finrank K (zeros W g)) with hz|hz
  · exact crossAux hd h hz
  have hs : ∀ w ∈ W, ∀ v ∈ W, f w • v - g v • w ∈ W :=
    fun w hw v hv => (W.neg_mem_iff.mp (by rw [neg_sub]; exact h v hv w hw))
  have hf := crossAux hd hs hz
  intro v hv w hw
  exact (W.sub_mem_iff_left (acts (hf w hw) hv)).mp (h v hv w hw)
end Wild
