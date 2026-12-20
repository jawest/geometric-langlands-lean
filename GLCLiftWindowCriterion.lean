import GLCLiftWindowBirth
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
variable {C B : Type u} [SmallCategory C] [SmallCategory B] {I₀ : Type u}
variable {D E : C ⥤ Ch k} {L : C ⥤ Finset I₀} {F : I₀ → Ch k}
open ApexSplit (pr sec)
open FieldStages (model)

theorem lifted (b : Birth L) (a : L ⋙ FieldStages.diagram F ≅ graded D) (x : C) :
    QuasiIso ((lift b a.hom).app x) := by
  haveI := proj_quasi (D.obj x)
  rw [← quasiIso_iff_comp_right _ (pr (D.obj x)),projection]
  infer_instance

theorem split [IsFiltered C] [L.Final] (p : PerfectNerve.Good A) :
    Preserved (nerveDiagram (L ⋙ FieldStages.diagram F)) A := by
  rw [← reindex,← restrict_iff]
  exact ⟨FiniteSupport.cone F,Direct.colimit F,(Direct.preserved F A p).2⟩

/-- Isomorphism of graded diagrams suffices with a compatible first
stage for each label. The lifted natural map was constructed above,
using the arbitrary cycle representatives only at those stages. -/
theorem criterion [IsFiltered C] [L.Final] (b : Birth L)
    (a : L ⋙ FieldStages.diagram F ≅ graded D) (p : PerfectNerve.Good A) :
    Preserved (nerveDiagram D) A :=
  (compare (lift b a.hom) (lifted b a)).mp (split p)

/-- Allows an arbitrary final presentation. No condition is imposed
on the complex or its maps outside that presentation. -/
theorem canonical_windows [IsFiltered B] [IsFiltered C] (R : B ⥤ C) [R.Final]
    {M : B ⥤ Finset I₀} [M.Final] (b : Birth M)
    (a : M ⋙ FieldStages.diagram F ≅ graded (R ⋙ D)) (p : PerfectNerve.Good A) :
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) (canonical D)) := by
  apply anyCone _ (Windows.coherent_colimit D)
  rw [restrict_iff R,reindex]
  exact criterion b a p

theorem finite_sums {X : Finset I₀ ⥤ Ch k}
    (a : FieldStages.diagram F ≅ graded X) (p : PerfectNerve.Good A) :
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) (canonical X)) :=
  anyCone (criterion (single I₀) a p) (Windows.coherent_colimit X)

theorem resolved [IsFiltered C] [L.Final] (v : D ⟶ L ⋙ FieldStages.diagram F)
    (q : ∀ i, QuasiIso (v.app i)) (p : PerfectNerve.Good A) :
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) (canonical D)) :=
  anyCone ((compare v q).mpr (split p)) (Windows.coherent_colimit D)

end GLCFoundations.LiftWindow
