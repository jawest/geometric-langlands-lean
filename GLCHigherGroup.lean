import GLCHigherColimit
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! The filtered universal property in abelian groups. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open MonoidalCategory Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.HigherRight
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CoherentNerve.Right ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}


variable {J : Type u} [SmallCategory J] [IsFiltered J] (D : J ⥤ Ch k) (n : ℕ)
def post (A : Ch k) (f : X ⟶ Y) : Classes A X n →+ Classes A Y n where
  toFun := induced f
  map_zero' := by
    rw [← zero_name,← zero_name (A:=A) (X:=Y)]
    exact congrArg name (send_unit f)
  map_add' := respects f

def groups (A : Ch k) (n : ℕ) : Ch k ⥤ AddCommGrp.{u+1} where
  obj X := AddCommGrp.of (Classes A X n)
  map f := AddCommGrp.ofHom (post n A f)
  map_id X := ConcreteCategory.coe_ext ((classesFunctor A n).map_id X)
  map_comp f g := ConcreteCategory.coe_ext ((classesFunctor A n).map_comp f g)

def groupColimit (a : PerfectNerve.Good A) :
    IsColimit ((groups A n).mapCocone (colimit.cocone D)) := by
  let G := CategoryTheory.forget AddCommGrp.{u+1}
  let F := D ⋙ groups A n
  letI : PreservesColimit F G := preservesColimit_of_preserves_colimit_cocone
    (AddCommGrp.FilteredColimits.colimitCoconeIsColimit.{u,u+1} F)
    (Types.TypeMax.colimitCoconeIsColimit.{u,u+1} (F ⋙ G))
  letI : ReflectsColimit F G := reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects G
  exact loopColimit D n a
end GLCFoundations.FilteredField.HigherRight
