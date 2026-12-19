import GLCDoubleRectCut
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.DoubleRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

variable (l r' : S _⦋4⦌) (e : S.δ 2 l = S.δ 2 r')

def piece (x : domain.{u}.obj t) := if Hit x 1 1 then S.map (cut x).op r' else S.map (cut x).op l

theorem onLeft {x : domain.{u}.obj t} (h : ¬ Hit x 1 1) :
    piece l r' x = S.map (cut x).op l := if_neg h

include e in
theorem onRight {x : domain.{u}.obj t} (h : ¬ Hit x 2 0) :
    piece l r' x = S.map (cut x).op r' := by
  by_cases p : Hit x 1 1
  · exact if_pos p
  obtain ⟨f,v⟩ := avoid p h
  rw [onLeft _ _ p,← v,op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply]
  exact congrArg (S.map f.op) e

/-- Gluing across the common face works in every simplicial degree,
including restrictions where a simplex changes panels. -/
def glue (e : S.δ 2 l = S.δ 2 r') : domain ⟶ S where
  app _ := piece l r'
  naturality t s f := by
    funext x
    change piece l r' (domain.map f x) = S.map f (piece l r' x)
    by_cases h : Hit x 1 1
    · have a := disjoint h
      rw [onRight _ _ e (fun p => a (hit_map f p)),onRight _ _ e a,
        ← FunctorToTypes.map_comp_apply]
      rfl
    rw [onLeft _ _ (fun p => h (hit_map f p)),onLeft _ _ h,
      ← FunctorToTypes.map_comp_apply]
    rfl

def atTime (i : Fin 2) : (Δ[3] : SSet.{u}) ⟶ domain where
  app t x := (x,SSet.stdSimplex.const 1 i t)
  naturality _ _ _ := rfl

def column (i : Fin 4) : (Δ[1] : SSet.{u}) ⟶ domain where
  app t x := (SSet.stdSimplex.const 3 i t,x)
  naturality _ _ _ := rfl

include e in
theorem ends :
    atTime 0 ≫ glue l r' e = SSet.yonedaEquiv.symm (S.δ 3 l) ∧
    atTime 1 ≫ glue l r' e = SSet.yonedaEquiv.symm (S.δ 1 r') := by
  let v : Δ[3] _⦋3⦌ := SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋3⦌)
  constructor
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    let x := (atTime 0).app _ v
    have h : ¬ Hit x 1 1 := by rintro ⟨_,_,q⟩; exact (by decide : (0 : Fin 2) ≠ 1) q
    have p : cut x = SimplexCategory.δ (3 : Fin 5) := by ext i : 3;fin_cases i <;> rfl
    change piece l r' x = _
    rw [onLeft _ _ h,p]; rfl
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    let x := (atTime 1).app _ v
    have h : ¬ Hit x 2 0 := by rintro ⟨_,_,q⟩; exact (by decide : (1 : Fin 2) ≠ 0) q
    have p : cut x = SimplexCategory.δ (1 : Fin 5) := by ext i : 3;fin_cases i <;> rfl
    change piece l r' x = _
    rw [onRight _ _ e h,p]; rfl

end GLCFoundations.DoubleRect
