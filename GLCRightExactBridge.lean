import GLCRightExactDetect
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.RightExact
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Right CoherentNerve.Corner
open FilteredField
open FilteredField.SpaceBridge (Cell smallProduct factor eventual)
variable {J : Type u} [SmallCategory J] {S T P : SSet.{u}} {F : J ⥤ SSet.{u}} {c : Cocone F}
variable {m n : ℕ} {i j : V.{u} n}
variable {k : Type u} [Field k] {A X Y : Ch k} {D : J ⥤ Ch k}


open CoherentNerve.Cocones
open SpaceBridge (representable collected coneOf)
open Spaces.Straight

variable [IsFiltered J]

/-- The full cocone test that remains after the ordinary right-space
comparison. Targets here can carry arbitrary coherent higher simplices. -/
theorem residual_iff (x : ConeData (nerveDiagram D) 0)
    (hx : ∀ d, Nonempty (IsColimit (Wide.result x d))) (a : PerfectNerve.Good A) :
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) x) ↔
    ∀ y : ConeData (SpaceBridge.diagram (D ⋙ representable A)) 0,
      Reflection.contracts (Right.space (S:=under (SpaceBridge.diagram (D ⋙ representable A))) (coneOf (collected A D)) y) := by
  have h := (Wide.field_iff x).mpr hx
  have r := Windows.coherent_colimit D
  have t : IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) x) ↔
      IsColimitVertex _ (SpaceBridge.actual A D) :=
    ⟨fun e => LiftWindow.anyCone ⟨x,h,e⟩ r,fun e => LiftWindow.anyCone ⟨_,r,e⟩ h⟩
  rw [t,SpaceBridge.criterion D a]
  letI := Spaces.quasicategory.{u}
  exact ⟨fun e => e.2,fun e => ⟨Assembly.under_quasi _,e⟩⟩

theorem comparison_desc (A : Ch k) (D : J ⥤ Ch k) :
    (collect A D).desc (target A D) = comparison A D :=
  ((collect A D).uniq (target A D) _ (leg_eq A D)).symm

theorem comparison_iso (a : BoundedFiniteFieldGrading A.X) :
    IsIso (comparison A D) := by
  let e := (collect A D).coconePointUniqueUpToIso (strictRight (colimit.isColimit D) a)
  rw [← comparison_desc]
  exact inferInstanceAs (IsIso e.hom)

end GLCFoundations.RightExact
