import Descent.GlobalInputs

namespace Seven.Descent.Global

open NumberField Archive
noncomputable section

variable {a : Side} {ps : List ℕ}

theorem basis_of_valid (a : Side) (hs : Valid ps) :
    Function.Injective (word ((generators a ps).map image)) := by
  let xs := (generators a ps).map image
  let ys := (primes a ps ++ units a).map image
  have hf : Free ys :=
    free_with_primes _ (fun _ h => (prime_entry hs h).1) (distinct _ hs)
  have eq : {u : Sq (K a) // u ∈ products xs} ≃ {u : Sq (K a) // u ∈ products ys} := by
    apply Equiv.subtypeEquivRight
    intro u
    simp only [xs,ys,generators,List.map_append,products_append]
    constructor <;> rintro ⟨v,hv,w,hw,rfl⟩ <;> exact ⟨w,hw,v,hv,mul_comm _ _⟩
  let f : (Fin xs.length → Bool) → {u : Sq (K a) // u ∈ products xs} :=
    fun b => ⟨_, word_mem xs b⟩
  have hsur : Function.Surjective f := by
    rintro ⟨u,hu⟩
    obtain ⟨b,hb⟩ := mem_word _ hu
    exact ⟨b,Subtype.ext hb⟩
  have hcard : Nat.card (Fin xs.length → Bool) = Nat.card {u : Sq (K a) // u ∈ products xs} := by
    rw [Nat.card_congr eq,hf.card,Nat.card_eq_fintype_card,Fintype.card_fun]
    simp [xs,ys,generators,add_comm]
  have hi := ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hsur,hcard⟩).1
  exact fun _ _ h => hi (Subtype.ext h)

def classes (r : Run) : List (Sq (K r.side)) := (input r).map cl

theorem classes_eq {r : Run} (hr : r ∈ allRuns) :
    classes r = (generators r.side (placesOf r)).map image := by
  rw [classes,input_eq hr,integralCols,List.map_map]
  rfl

theorem independent {r : Run} (hr : r ∈ allRuns) : Function.Injective (word (classes r)) := by
  rw [classes_eq hr]
  exact basis_of_valid _ (valid_run hr).1

theorem supported_iff {r : Run} (hr : r ∈ allRuns) (c : Sq (K r.side)) :
    Supported (placesOf r) c ↔ c ∈ products (classes r) := by
  rw [classes_eq hr]
  exact ⟨mem_of_supported (valid_run hr).1,supported_of_mem (valid_run hr).1⟩

abbrev SClasses (r : Run) := {c : Sq (K r.side) // Supported (placesOf r) c}

def coordinates {r : Run} (hr : r ∈ allRuns) :
    (Fin (classes r).length → Bool) ≃ SClasses r :=
  Equiv.ofBijective (fun b => ⟨_,(supported_iff hr _).mpr (word_mem (classes r) b)⟩)
    ⟨fun _ _ h => independent hr (congrArg Subtype.val h),fun ⟨x,hx⟩ => by
      obtain ⟨b,hb⟩ := mem_word _ ((supported_iff hr _).mp hx)
      exact ⟨b,Subtype.ext hb⟩⟩

theorem column_length (r : Run) : r.columns.length = (classes r).length := by
  simp [Run.columns,classes,input]

def globalBasis {r : Run} (hr : r ∈ allRuns) :
    (Fin r.columns.length → Bool) ≃ SClasses r :=
  (Equiv.arrowCongr (finCongr (column_length r)) (Equiv.refl Bool)).trans (coordinates hr)

theorem supported_size {r : Run} (hr : r ∈ allRuns) :
    Nat.card (SClasses r) = 2^r.columns.length := by
  rw [← Nat.card_congr (globalBasis hr),Nat.card_eq_fintype_card,Fintype.card_fun]
  simp

#print axioms unit_range
#print axioms support_iff
#print axioms globalBasis
#print axioms supported_size

end
end Seven.Descent.Global
