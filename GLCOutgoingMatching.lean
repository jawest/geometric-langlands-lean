import GLCOutgoingBoundary

/-! # Kan lifting against compatible data over every proper substage -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "M" => Mod k
variable (T : CochainComplex (ModuleCat.{u} k) ℤ)
open Simplicial Opposite CochainComplex.HomComplex TruncatedHom ConnectiveFiber
namespace Outgoing
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ}
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)
open MappingFiber FiberCone

open SimplicialModule
open scoped SSet.modelCategoryQuillen
variable (s : Finset (vectors X))

abbrev matchingDiagram := (cover (cell X) s).op ⋙ maps T

def matchingIso : mappingModule k ((stages X).obj (visible s)) T ≅
    limit (matchingDiagram T X s) :=
  (moduleLimit T (c := boundary (cell X) s) (boundaryColimit (cell X) s)).conePointUniqueUpToIso
    (limit.isLimit (matchingDiagram T X s))

theorem matching_π (t : Proper s) :
    (matchingIso T X s).hom ≫ limit.π (matchingDiagram T X s) (op t) =
      restrict k T ((stages X).map (homOfLE (le_visible s t))) := by
  rw [← maps_restrict]
  exact limit.lift_π ((maps T).mapCone (boundary (cell X) s).op) (op t)

def matchingMap : mappingModule k ((stages X).obj s) T ⟶ limit (matchingDiagram T X s) :=
  restrict k T ((stages X).map (homOfLE (visible_le s))) ≫ (matchingIso T X s).hom

theorem matchingMap_π (t : Proper s) :
    matchingMap T X s ≫ limit.π (matchingDiagram T X s) (op t) =
      restrict k T ((stages X).map (homOfLE (le_of_lt t.property))) := by
  rw [matchingMap,assoc,matching_π,restrict_comp,← (stages X).map_comp]
  rfl

def matchingSection : limit (matchingDiagram T X s) ⟶ mappingModule k ((stages X).obj s) T :=
  (matchingIso T X s).inv ≫ sectionMap T X (homOfLE (visible_le s))

theorem matching_split : matchingSection T X s ≫ matchingMap T X s = 𝟙 _ := by
  rw [matchingSection,matchingMap,assoc,← assoc (sectionMap _ _ _),transition_split,id_comp,
    Iso.inv_hom_id]

theorem matching_fibration :
    HomotopicalAlgebra.Fibration (underlyingMap (matchingMap T X s)) :=
  fibration_of_moore_surjective _ (fun n =>
    moore_surjective _ _ (matching_split T X s) (n+1))

theorem matching_isIso (e : 1 < s.card) : IsIso (matchingMap T X s) := by
  have i : IsIso (homOfLE (visible_le s)) :=
    ⟨⟨homOfLE (le_of_eq (visible_eq s e).symm),Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩
  rw [matchingMap,← maps_restrict]
  infer_instance

/-- The same limiting cones compute ordinary limits after forgetting
to simplicial sets. This applies to the whole tower and to the
restriction to the strict predecessors of any single stage. -/
def forgetLimit {J : Type u} [Category.{u} J] {D : J ⥤ SimplicialObject M}
    {c : Cone D} (h : IsLimit c) : IsLimit ((forgetToSSet k).mapCone c) := by
  letI : PreservesLimitsOfShape J (forgetToSSet k) := by
    apply preservesLimitsOfShape_of_evaluation
    intro j
    exact inferInstanceAs (PreservesLimitsOfShape J
      ((evaluation SimplexCategoryᵒᵖ M).obj j ⋙ forget M))
  exact isLimitOfPreserves (forgetToSSet k) h

def towerSpaceLimit :
    IsLimit ((forgetToSSet k).mapCone ((maps T).mapCone (splitCocone X).op)) :=
  forgetLimit (moduleLimit T (strictColimit X))

def matchingSpaceLimit :
    IsLimit ((forgetToSSet k).mapCone (limit.cone (matchingDiagram T X s))) :=
  forgetLimit (limit.isLimit _)

end Outgoing
end GLCFoundations.FieldStages
