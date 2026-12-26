import GLCHigherAdjacent

/-! The ordered composition horn on a positive sphere has three
potentially nonzero faces. All the remaining faces are fixed. -/
open CategoryTheory Simplicial
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.HigherMoore
variable {k : Type u} [Field k] (X : SimplicialObject (ModuleCat.{u} k)) {n : ℕ}

theorem horn (x y z : closed X n) :
    (∃ t : X _⦋n+2⦌, (X.δ 0).hom t = y.val ∧ (X.δ 1).hom t = z.val ∧
      (X.δ (1 : Fin (n+2)).succ).hom t = x.val ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ (1 : Fin (n+2)).succ → (X.δ j).hom t = 0) ↔
      cls X n x + cls X n y = cls X n z := by
  let w := (X.σ 1).hom x.val
  let p := (1 : Fin (n+2)).succ
  have a : (1 : Fin (n+2)).castSucc = 1 := rfl
  have b : p ≠ 0 := Fin.succ_ne_zero _
  have c : p ≠ 1 := by
    intro e
    have q : (1 : ℕ)+1 = 1 := congrArg Fin.val e
    omega
  have h : (X.δ 0).hom w = 0 := by
    unfold w
    rw [dup,a,if_neg (not_or.mpr ⟨Fin.zero_ne_one,b.symm⟩)]
  have g : (X.δ 1).hom w = x.val := by
    unfold w
    rw [dup,a,if_pos (Or.inl rfl)]
  have f : (X.δ p).hom w = x.val := by
    unfold w
    rw [dup,if_pos (Or.inr rfl)]
  have o (j : Fin (n+3)) (q : j ≠ 1) (r : j ≠ p) : (X.δ j).hom w = 0 := by
    unfold w
    rw [dup,a,if_neg (not_or.mpr ⟨q,r⟩)]
  rw [add_comm (cls X n x),← eq_sub_iff_add_eq,← map_sub]
  constructor
  · rintro ⟨t,v,u,d,e⟩
    apply adjacent X y (z-x) 0 (t-w)
    · rw [Fin.castSucc_zero,map_sub,v,h,sub_zero]
    · change (X.δ 1).hom (t-w) = _
      rw [map_sub,u,g]; rfl
    intro j j0 j1
    rw [map_sub]
    by_cases jp : j = p
    · subst j
      exact sub_eq_zero.mpr (d.trans f.symm)
    rw [e _ j0 j1 jp,o j j1 jp,sub_zero]
  intro eq
  obtain ⟨t,v,u,e⟩ := realize X y (z-x) eq
  change (X.δ 1).hom t = z.val - x.val at u
  refine ⟨t+w,by rw [map_add,v,h,add_zero],by rw [map_add,u,g,sub_add_cancel],?_,?_⟩
  · change (X.δ p).hom (t+w) = _
    rw [map_add,e _ b c,f,zero_add]
  intro j j0 j1 jp
  rw [map_add,e j j0 j1,o j j1 jp,add_zero]

end GLCFoundations.HigherMoore
