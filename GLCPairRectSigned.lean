import GLCPairRectStrict
open scoped GLCFoundations.FieldStages.Weights
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PairRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open FiberCone.Cospan (line z)
open Square.Rational (C)
open LinearPost.Signed
namespace Sample
abbrev A := M line line

open FiberCone (push push_eq)

theorem nontrivial : Control.f ≠ 𝟙 A := by
  intro h
  apply DoubleRect.Sample.no_id.2
  have q : LinearPost.decode (mappingUnitEquiv ℚ line line z ≫ act line line line) =
      LinearPost.decode (mappingUnitEquiv ℚ line line (𝟙 line) ≫ act line line line) := by
    refine (arrow_eq line z).trans (h.trans ?_)
    refine Eq.trans ?_ (arrow_eq line (𝟙 line)).symm
    rw [push_eq,postcompose_id,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
    rfl
  have p := (nameEquiv A A).symm.injective q
  apply (mappingUnitEquiv ℚ line line).injective
  have l := congrArg (fun r => r ≫ unitEval line line) p
  dsimp only at l
  rw [assoc,assoc,section_eq] at l
  erw [Category.comp_id,Category.comp_id] at l
  exact l

def arrowAt (b : Bool) : A ⟶ A := if b then 𝟙 A else Control.f

end Sample

end GLCFoundations.PairRect
