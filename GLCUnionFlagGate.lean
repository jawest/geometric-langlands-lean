import GLCUnionFlagCover
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution
variable {J : Type u} {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} q}
open FiniteSupport (small put enter takeAt up)

def gate (u : (Right.leg i).obj t) (a : I.obj t) : (Right.leg (old i)).obj t where
  obj r := {
    I := {z | z = endPt _ ∨ (∃ x : V p, old x ∈ (u.obj r).I ∧ old (old x) = z) ∨
      (a.down.toOrderHom r = 1 ∧ old (endPt p) = z)}
    left := .inr (.inl ⟨i,(u.obj r).left,rfl⟩)
    right := .inl rfl
    left_le := by
      rintro _ (rfl|⟨x,h,rfl⟩|⟨_,rfl⟩)
      · exact le_end _
      · exact (u.obj r).left_le (old x) h
      exact le_end (old i)
    le_right := fun _ _ => le_end _ }
  map f := by
    refine ⟨⟨?_⟩⟩
    rintro _ (h|⟨x,h,e⟩|⟨h,e⟩)
    · exact .inl h
    · exact .inr (.inl ⟨x,(u.map f).1.1 h,e⟩)
    exact .inr (.inr ⟨le_antisymm (Fin.le_last _) (h.ge.trans
      (a.down.toOrderHom.monotone (leOfHom f))),e⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem gate_mem (u : (Right.leg i).obj t) (a : I.obj t) (r) (z : V.{u} (p+1)) :
    old z ∈ ((gate u a).obj r).I ↔
      (∃ x : V p, old x ∈ (u.obj r).I ∧ old x = z) ∨
      (a.down.toOrderHom r = 1 ∧ endPt p = z) := by
  refine ⟨?_,?_⟩
  · rintro (h|⟨x,h,e⟩|⟨h,e⟩)
    · exact (old_ne z h).elim
    · exact .inl ⟨x,h,old_inj e⟩
    exact .inr ⟨h,old_inj e⟩
  rintro (⟨x,h,rfl⟩|⟨h,rfl⟩)
  · exact .inr (.inl ⟨_,h,rfl⟩)
  exact .inr (.inr ⟨h,rfl⟩)

theorem gate_zero (u : (Right.leg i).obj t) : gate u (clock t 0) = send (Right.initial p) u := by
  apply Prism.has_ext (m := t.unop.len)
  intro r x
  rw [Prism.Has,Prism.Has,gate_mem,send_old,or_iff_left]
  · rfl
  exact fun h => (by decide : (0 : Fin 2) ≠ 1) h.1

end Resolution
end GLCFoundations.Spaces.Subsets
