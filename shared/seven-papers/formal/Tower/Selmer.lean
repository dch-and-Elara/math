import Descent.KummerBridge

namespace Seven.Tower.LocalGlobal
open Seven.Descent
noncomputable section

variable {V : Type*} {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {L : V → Type*} [∀ v, AddCommGroup (L v)]
    (loc : ∀ v, G →+ L v) (δ : H →+ G)

/-- The localisation targets may depend on the place, with no
assumption that the coefficient module remains unchanged. -/
def sha := (AddMonoidHom.pi loc).ker

def selmer := ((AddMonoidHom.pi loc).comp δ).ker

lemma sha_iff (x : G) : x ∈ sha loc ↔ ∀ v, loc v x = 0 := by
  change (fun v => loc v x) = (fun _ => 0) ↔ _
  exact funext_iff

lemma selmer_iff (x : H) : x ∈ selmer loc δ ↔ ∀ v, loc v (δ x) = 0 := by
  exact sha_iff loc (δ x)

def primary : AddSubgroup G where
  carrier := {x | x ∈ sha loc ∧ ∃ n : ℕ, (2^n:ℕ) • x = 0}
  zero_mem' := ⟨(sha loc).zero_mem,0,smul_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,n,hn⟩ ⟨hy,m,hm⟩
    refine ⟨(sha loc).add_mem hx hy,n+m,?_⟩
    rw [smul_add,pow_add,mul_smul _ _ y,hm,smul_zero,add_zero,mul_comm,mul_smul,hn,smul_zero]
  neg_mem' := by
    rintro x ⟨hx,n,hn⟩
    exact ⟨(sha loc).neg_mem hx,n,by rw [smul_neg,hn,neg_zero]⟩

def includeKernel : δ.ker →+ selmer loc δ :=
  (δ.ker).inclusion (by
    intro x hx
    rw [selmer_iff,AddMonoidHom.mem_ker.mp hx]
    exact fun v => (loc v).map_zero)

variable (range2 : ∀ x : G, x ∈ δ.range ↔ (2:ℕ) • x = 0)

def restrict : selmer loc δ →+ twoSubgroup (primary loc) := by
  have h2 (x : selmer loc δ) : (2:ℕ) • δ x = 0 :=
    (range2 _).mp ⟨x,rfl⟩
  refine {
    toFun := fun x => ⟨⟨δ x, x.property, 1, by simpa using h2 x⟩, ?_⟩
    map_zero' := ?_
    map_add' := ?_ }
  · exact Subtype.ext (h2 x)
  · exact Subtype.ext (Subtype.ext δ.map_zero)
  · intro x y
    exact Subtype.ext (Subtype.ext (δ.map_add x y))

theorem onto : Function.Surjective (restrict loc δ range2) := by
  intro x
  have ht : (2:ℕ) • x.val.val = 0 := congrArg Subtype.val x.property
  obtain ⟨y,hy⟩ := (range2 _).mpr ht
  have h : y ∈ selmer loc δ := by
    rw [selmer_iff,hy]
    exact (sha_iff loc _).mp x.val.property.1
  exact ⟨⟨y,h⟩,Subtype.ext (Subtype.ext hy)⟩

theorem exact_kernel : (includeKernel loc δ).range = (restrict loc δ range2).ker := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact Subtype.ext (Subtype.ext (AddMonoidHom.mem_ker.mp y.property))
  · intro hx
    have h : δ x = 0 := congrArg (fun z : twoSubgroup (primary loc) => z.val.val)
      (AddMonoidHom.mem_ker.mp hx)
    exact ⟨⟨x,h⟩,Subtype.ext rfl⟩

/-- Only global exactness and the identification of the local test with
the archived system are needed. Exactness after imposing all local
conditions and passage to the two-primary part are proved here. -/
theorem count [Fintype (Two (primary loc))] (r : ℕ) (columns : List ℕ)
    (hk : Nat.card δ.ker = 2^(r+1)) (mat : selmer loc δ ≃ Solutions columns 0)
    (hr : ∀ x : G, x ∈ δ.range ↔ (2:ℕ) • x = 0) :
    KummerCount (primary loc) r (Matrix.ways columns 0) :=
  kummerCount_of_exact_matrix r columns (includeKernel loc δ) (restrict loc δ hr)
    (fun _ _ h => Subtype.ext (congrArg (fun v : selmer loc δ => v.val) h))
    (onto loc δ hr) (exact_kernel loc δ hr) hk mat

end
#print axioms count
end Seven.Tower.LocalGlobal
