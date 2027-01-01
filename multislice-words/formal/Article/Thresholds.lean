import Article.Sufficient

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

/-- k=2 changes one 2 and one 1 to a 3. k=1 changes two
ones to an additional pair, with a preexisting pair required. -/
theorem exception_needed {D : AddSubgroup (Word I B → G)}
    (hi : D ≤ CCode I G μ ν) (len : Fintype.card I=size μ)
    (m : f∈D) (op : (supp f).card=price μ) (hx : f x≠0)
    (e : 2*twos μ < (active univ (supp f)).card) :
    (fits μ ν 2 ∨ fits μ ν 1) ∧ (Rich univ (supp f) (twos μ) → 2 ≤ twos μ ∧ fits μ ν 1) := by
  have v := valid_of len (hi m) (show f≠0 from fun q => hx (congrFun q x))
  have h := mem_supp.mpr hx
  obtain ⟨d,t,g,b,r⟩ := threshold_needed v op h e
  have k := changeFits ((hi m).1 x hx) (v.fits h)
  have c : 2 ≤ ones μ → fits μ ν 1 := fun p =>
    ⟨⟨⟨d,t⟩,.inr ⟨rfl,p⟩⟩,(k _).mpr g⟩
  refine ⟨?_,fun u => ⟨(r u).1,c (r u).2⟩⟩
  by_cases p : 2 ≤ ones μ
  · exact .inr (c p)
  exact .inl ⟨⟨⟨d,t⟩,.inl rfl⟩,(k _).mpr (b (by omega))⟩

theorem exception_exists (c : G) (nc : c ≠ 0)
    (len : Fintype.card I=size μ) (hn : Fintype.card I=∑ b,ν b)
    {k} (h : fits μ ν k) (q : Prop) (crit : q → k=1 ∧ 2≤twos μ ∧ c+c=0) :
    ∃ f ∈ ACode I G μ ν, (∃ x,f x=c) ∧ (supp f).card=price μ ∧
      ¬ Elementary univ μ (supp f) ∧ (q → Rich univ (supp f) (twos μ)) := by
  let _ := functions_exist len
  obtain ⟨π,x,b,u,e,g⟩ := prepare hn len h
  obtain ⟨f,m,t,r⟩ := construct_exception g (by simpa) h.1 u nc q crit
  have l := m.member
  rw [local_full,e] at l
  exact ⟨f,l,⟨x,m.anchor⟩,m.card,fun a => t.ne a.active_count.symm,r⟩

theorem H11 [Nontrivial G] (len : Fintype.card I=size μ) (hn : Fintype.card I=∑ b,ν b)
    (D : AddSubgroup (Word I B → G)) (lo : ACode I G μ ν ≤ D) (hi : D ≤ CCode I G μ ν) :
    (∃ f∈D, (supp f).card=price μ ∧ ¬Elementary univ μ (supp f)) ↔
      fits μ ν 2 ∨ fits μ ν 1 := by
  constructor
  · rintro ⟨f,m,e,n⟩
    let _ := functions_exist len
    obtain ⟨x,hx⟩ := card_pos.mp (e.trans_gt (cost_pos μ))
    have h := mem_supp.mp hx
    have s := valid_of len (hi m) (show f≠0 from fun q => h (congrFun q x))
    exact (exception_needed hi len m e h (lt_of_not_ge (mt (elementary s e) n))).1
  intro h
  obtain ⟨c,g⟩ := exists_ne (0:G)
  obtain ⟨k,t⟩ : ∃ k, fits μ ν k := h.elim (fun a => ⟨2,a⟩) (fun a => ⟨1,a⟩)
  obtain ⟨f,m,_,e,n,_⟩ := exception_exists c g len hn t False False.elim
  exact ⟨f,lo m,e,n⟩

theorem H11a (len : Fintype.card I=size μ) (hn : Fintype.card I=∑ b,ν b)
    (D : AddSubgroup (Word I B → G)) (lo : ACode I G μ ν ≤ D) (hi : D ≤ CCode I G μ ν)
    (c : G) (n : c≠0) (t : c+c=0) :
    (∃ f∈D, (∃ x,f x=c) ∧ (supp f).card=price μ ∧
      ¬∃ g∈CCode I ℤ μ ν, supp g=supp f) ↔
      2≤twos μ ∧ fits μ ν 1 := by
  constructor
  · rintro ⟨f,m,⟨x,hx⟩,e,k⟩
    have rich := not_not.mp (mt (integer_iff len (hi m) e).mpr k)
    have u := hx.trans_ne n
    have s := valid_of len (hi m) (show f≠0 from fun q => u (congrFun q x))
    exact (exception_needed hi len m e u (rich_extra s e rich)).2 rich
  rintro ⟨d,h⟩
  obtain ⟨f,m,u,e,_,r⟩ := exception_exists c n len hn h True (fun _ => ⟨rfl,d,t⟩)
  exact ⟨f,lo m,u,e,fun g => (integer_iff len (a_to_c m) e).mp g (r trivial)⟩

#print axioms H11
#print axioms H11a

end
end Multislice
