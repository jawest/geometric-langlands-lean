import GLCLiftWindowExtend
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}
open MonoidalCategory EndpointPath PathExtension
open Cylinder (Witness)
open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] {A : Ch k}

def Preserved {X : SSet.{u+1}} (d : X ⟶ ambient k) (A : Ch k) :=
  ∃ x : ConeData d 0, IsColimitVertex d x ∧
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) x)

theorem anyCone {X : SSet.{u+1}} {d : X ⟶ ambient k} (a : Preserved d A)
    {x : ConeData d 0} (c : IsColimitVertex d x) :
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) x) := by
  obtain ⟨_,h,t⟩ := a
  exact FiniteSubcomplex.Envelope.transfer (Spaces.toSpaces A) h c t

set_option maxHeartbeats 2200000 in
theorem restrict_iff {C B : Type u} [SmallCategory C] [SmallCategory B]
    [IsFiltered C] (F : C ⥤ B) [F.Final] (d : shape B ⟶ ambient k) :
    Preserved d A ↔ Preserved (act F ≫ d) A := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  constructor
  · rintro ⟨x,h,p⟩
    exact ⟨_,(CommaFinal.detect F d x).mp h,(CommaFinal.detect F (d ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x)).mp p⟩
  rintro a
  obtain ⟨x,h,_⟩ := CommaFinal.realize F d a.choose a.choose_spec.1
  exact ⟨x,h,(CommaFinal.detect F (d ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x)).mpr (anyCone (d:=act F ≫ d) (x:=(Cocones.restrict (act F) rfl).app _ x) a ((CommaFinal.detect F d x).mp h))⟩

theorem along [IsFiltered J] {H : Box J ⟶ ambient k} (h : Marked H) :
    Preserved (row H 0) A ↔ Preserved (row H 1) A := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  obtain ⟨d,e,_⟩ := prolong h
  rw [← e 0,← e 1,← restrict_iff,← restrict_iff]

end GLCFoundations.LiftWindow
