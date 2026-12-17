import GLCSimplexStageCylinder

/-! # Comparison for a general perfect representative -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "Ch" => SquareTotal.Ch k
local notation "M" => Mod k
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)
open Simplicial Opposite CochainComplex.HomComplex TruncatedHom ConnectiveFiber
namespace Mapping
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ}
open MonoidalCategory SimplicialModule PathExtension EndpointPath MappingFiber


abbrev total (A : CochainComplex (ModuleCat.{u} k) ℤ) :=
  colimit (stages X ⋙ maps A)

abbrev leg (A : CochainComplex (ModuleCat.{u} k) ℤ) (s : Finset (vectors X)) :
    mappingModule k A ((stages X).obj s) ⟶ total X A :=
  colimit.ι (stages X ⋙ maps A) s

def compareMap (A : CochainComplex (ModuleCat.{u} k) ℤ) :
    total X A ⟶ mappingModule k A (model X) :=
  colimit.desc _ ((maps A).mapCocone (splitCocone X))

theorem compare_leg (s : Finset (vectors X)) :
    leg X A s ≫ compareMap X A = (maps A).map (inc X s) :=
  colimit.ι_desc ((maps A).mapCocone (splitCocone X)) s

def change (f : A ⟶ B) : total X B ⟶ total X A :=
  colimMap (whiskerLeft (stages X) (act f))

theorem change_leg (f : A ⟶ B) (s : Finset (vectors X)) :
    leg X B s ≫ change X f = restrict k ((stages X).obj s) f ≫ leg X A s := by
  rw [← act_app]
  exact ι_colimMap (whiskerLeft (stages X) (act f)) s

theorem compare_natural (f : A ⟶ B) :
    change X f ≫ compareMap X A = compareMap X B ≫ restrict k (model X) f := by
  apply colimit.hom_ext
  intro s
  change leg X B s ≫ _ = leg X B s ≫ _
  rw [← assoc,change_leg,assoc,compare_leg,← assoc,compare_leg,← act_app,← act_app]
  exact ((act f).naturality (inc X s)).symm

abbrev project (A : CochainComplex (ModuleCat.{u} k) ℤ) : A ⟶ A :=
  fieldCohomologyModelProjection A ≫ fieldCohomologyModelMap A

def back (a : PerfectNerve.Good A) : mappingModule k A (model X) ⟶ total X A :=
  restrict k (model X) (fieldCohomologyModelMap A) ≫
    (comparisonIso X (A := model A) a).inv ≫ change X (fieldCohomologyModelProjection A)

theorem restrict_project :
    restrict k X (fieldCohomologyModelMap A) ≫ restrict k X (fieldCohomologyModelProjection A) =
      restrict k X (project A) := by
  rw [restrict_eq,restrict_eq,restrict_eq,project,precompose_comp,Functor.map_comp,
    Functor.map_comp]

theorem back_compare (a : PerfectNerve.Good A) :
    back X a ≫ compareMap X A = restrict k (model X) (project A) := by
  rw [back,assoc,assoc,compare_natural]
  change _ ≫ (comparisonIso X (A := model A) a).inv ≫
    (comparisonIso X (A := model A) a).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc,restrict_project]

theorem compare_back (a : PerfectNerve.Good A) :
    compareMap X A ≫ back X a = change X (project A) := by
  rw [back,← assoc,← compare_natural,assoc]
  change _ ≫ (comparisonIso X (A := model A) a).hom ≫
    (comparisonIso X (A := model A) a).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
  apply colimit.hom_ext
  intro s
  change leg X A s ≫ _ = leg X A s ≫ _
  rw [← assoc,change_leg,assoc,change_leg,change_leg,← assoc,restrict_project]

end Mapping
end GLCFoundations.FieldStages
