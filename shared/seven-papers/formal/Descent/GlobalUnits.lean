import Descent.GlobalClasses
import Descent.GlobalClass
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

namespace Seven.Descent.Global

open NumberField
noncomputable section

set_option maxHeartbeats 800000
variable {a : Side}

def image (x : O a) : Sq (K a) := cl (x : K a)

def unitMap (a : Side) : (O a)ˣ →* Sq (K a) :=
  (quotient _).comp (Units.map (algebraMap (O a) (K a)).toMonoidHom)

theorem unitMap_eq (x : (O a)ˣ) : unitMap a x = image x.val :=
  (cl_unit (Units.map (algebraMap (O a) (K a)).toMonoidHom x)).symm

theorem img_mul {x y : O a} (hx : x ≠ 0) (hy : y ≠ 0) :
    image (x*y) = image x * image y :=
  cl_mul (x := (x : K a)) (y := (y : K a))
    (fun h => hx (RingOfIntegers.ext h)) (fun h => hy (RingOfIntegers.ext h))

theorem units_ok (a : Side) : ∀ x ∈ units a, IsUnit x := by
  cases a
  · simp [units,unitsJ]
    exact ⟨IsUnit.of_mul_eq_one (elem .J (-1) 0 0 0) (by apply RingOfIntegers.ext; decide +kernel),
      IsUnit.of_mul_eq_one (elem .J 0 0 2 (-1)) (by apply RingOfIntegers.ext; decide +kernel),
      IsUnit.of_mul_eq_one (elem .J (-2) 1 2 (-1)) (by apply RingOfIntegers.ext; decide +kernel),
      IsUnit.of_mul_eq_one (elem .J 1 1 (-1) 0) (by apply RingOfIntegers.ext; decide +kernel)⟩
  · simp [units,unitsB]
    exact ⟨IsUnit.of_mul_eq_one (elem .B (-1) 0 0 0) (by apply RingOfIntegers.ext; decide +kernel),
      IsUnit.of_mul_eq_one (elem .B 2 1 0 0) (by apply RingOfIntegers.ext; decide +kernel),
      IsUnit.of_mul_eq_one (elem .B (-7) (-4) 5 3) (by apply RingOfIntegers.ext; decide +kernel)⟩

theorem prod_lift {xs : List (O a)} {b : Sq (K a)}
    (h : ∀ x ∈ xs, x ≠ 0) (hb : b ∈ products (xs.map image)) :
    ∃ y ∈ products xs, y ≠ 0 ∧ image y = b := by
  induction xs generalizing b with
  | nil =>
    simp [products] at hb
    exact ⟨1,by simp [products],one_ne_zero,by rw [hb]; exact cl_one⟩
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht (c : Sq (K a)) := @ih c (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases List.mem_append.mp hb with hm|hm
    · obtain ⟨y,hy,hn,rfl⟩ := ht _ hm
      exact ⟨y,List.mem_append_left _ hy,hn,rfl⟩
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
      obtain ⟨y,hy,hn,rfl⟩ := ht _ hc
      exact ⟨x*y,List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩),mul_ne_zero hx hn,img_mul hx hn⟩

theorem products_map {M N : Type*} [CommMonoid M] [CommMonoid N] (f : M →* N)
    {xs : List M} {x : M} (h : x ∈ products xs) : f x ∈ products (xs.map f) := by
  induction xs generalizing x with
  | nil => simp [products] at h; simp [products,h]
  | cons a xs ih =>
    rcases List.mem_append.mp h with hm|hm
    · exact List.mem_append_left _ (ih hm)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih hy,(map_mul _ _ _).symm⟩)

theorem test_free {xs : List (O a)} (hn : ∀ x ∈ xs, x ≠ 0)
    (ht : independentTest (xs.map (fun x : O a => (x : K a))) = true) :
    Free (xs.map image) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have h := fun y (hy : y ∈ xs) => hn y (List.mem_cons_of_mem _ hy)
    obtain ⟨hm,hr⟩ := Bool.and_eq_true_iff.mp ht
    refine ⟨?_,ih h hr⟩
    intro hx
    obtain ⟨y,hy,hne,he⟩ := prod_lift h hx
    have heq : image (x*y) = 1 := by rw [img_mul (hn x (by simp)) hne,he,sq_id]
    have hs := squareTest_of_square _ ((cl_eq _).mp heq)
    have hy' : (y : K a) ∈ products (xs.map (fun t : O a => (t : K a))) :=
      products_map (algebraMap (O a) (K a)).toMonoidHom hy
    have h0 : (!squareTest ((x : K a) * (y : K a))) = true := List.all_eq_true.mp hm _ hy'
    exact Bool.noConfusion ((congrArg (!·) hs).symm.trans h0)

theorem free_units (a : Side) : Free ((units a).map image) :=
  test_free (fun x hx => (units_ok a x hx).ne_zero) (unit_independent a)

theorem parity_pow {L : Type*} [Field L] (x : Sq L) (n : ℤ) :
    x^n = if n%2 = 1 then x else 1 := by
  have he : x^n = x^(n%2) := by
    calc
      _ = x^(n%2+2*(n/2)) := by rw [Int.emod_add_mul_ediv]
      _ = _ := by rw [zpow_add,zpow_mul,show x^(2:ℤ) = 1 by simpa [sq] using sq_id x,one_zpow,mul_one]
  rw [he]
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with e|e <;> simp [e]

abbrev U (a : Side) := (unitMap a).range

theorem unit_bound (a : Side) :
    Finite (U a) ∧ Nat.card (U a) ≤ 2^(NumberField.Units.rank (K a) + 1) := by
  let F := unitMap a
  let r := NumberField.Units.rank (K a)
  let u := NumberField.Units.fundSystem (K a)
  obtain ⟨ζ,hζ⟩ := exists_zpow_surjective (NumberField.Units.torsion (K a))
  let f : Bool × (Fin r → Bool) → U a := fun b =>
    F.rangeRestrict ((if b.1 then ζ.val else 1)*∏ i, if b.2 i then u i else 1)
  have surj : Function.Surjective f := by
    rintro ⟨_,v,rfl⟩
    obtain ⟨⟨η,e⟩,hv,_⟩ := NumberField.Units.exist_unique_eq_mul_prod (K a) v
    obtain ⟨n,rfl⟩ := hζ η
    refine ⟨(decide (n%2=1),fun i => decide (e i%2=1)),Subtype.ext ?_⟩
    change F ((if decide (n%2=1) then ζ.val else 1) *
      ∏ i, if decide (e i%2=1) then u i else 1) = F v
    rw [hv]
    simp only [u,F,map_mul,map_prod,map_zpow,parity_pow,apply_ite,map_one,decide_eq_true_eq,Subgroup.coe_zpow]
  exact ⟨Finite.of_surjective _ surj, (Nat.card_le_card_of_surjective f surj).trans_eq
    (by rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun]; simp [r,pow_succ,mul_comm])⟩

theorem unit_rank_le (a : Side) : NumberField.Units.rank (K a) + 1 ≤ (units a).length := by
  rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  have hi := signature_sum a
  cases a
  · change _ ≤ 4; omega
  · change _ ≤ 3; have := complex_B; omega

theorem unit_range (a : Side) (x : Sq (K a)) :
    x ∈ products ((units a).map image) ↔ x ∈ U a := by
  let W := {x : Sq (K a) // x ∈ products ((units a).map image)}
  have hmem (y : W) : y.val ∈ U a := by
    obtain ⟨u,hu,_,he⟩ := prod_lift (fun z hz => (units_ok a z hz).ne_zero) y.property
    have hunit : IsUnit u := by
      suffices ∀ xs : List (O a), (∀ t ∈ xs, IsUnit t) → ∀ t ∈ products xs, IsUnit t from
        this _ (units_ok a) _ hu
      intro xs
      induction xs with
      | nil => simp [products]
      | cons t xs ih =>
        intro ht v hv
        have hi := ih (fun z hz => ht z (List.mem_cons_of_mem _ hz))
        rcases List.mem_append.mp hv with hm|hm
        · exact hi v hm
        · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
          exact (ht t (by simp)).mul (hi w hw)
    obtain ⟨v,rfl⟩ := hunit
    exact ⟨v,(unitMap_eq v).trans he⟩
  let i : W → U a := fun y => ⟨y.val,hmem y⟩
  have inj : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun z : U a => z.val) h)
  obtain ⟨hf,hc⟩ := unit_bound a
  have he : Nat.card W = Nat.card (U a) := by
    refine (Nat.card_le_card_of_injective i inj).antisymm ?_
    change _ ≤ Nat.card {x : Sq (K a) // x ∈ products ((units a).map image)}
    rw [(free_units a).card,List.length_map]
    exact hc.trans (Nat.pow_le_pow_right (by decide) (unit_rank_le a))
  refine ⟨fun h => hmem ⟨x,h⟩,fun h => ?_⟩
  obtain ⟨y,hy⟩ := ((Nat.bijective_iff_injective_and_card i).mpr ⟨inj,he⟩).2 ⟨x,h⟩
  exact (show y.val = x from congrArg Subtype.val hy) ▸ y.property

end
end Seven.Descent.Global
