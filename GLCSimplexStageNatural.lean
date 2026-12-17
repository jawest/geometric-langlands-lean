import GLCSimplexStageColimit

/-! # The comparison isomorphism is natural in the source -/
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

def comparisonIso (a : BoundedFiniteFieldGrading A.X) :
    colimit (stages X ⋙ maps A) ≅ mappingModule k A (model X) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (moduleColimit X a)

theorem comparison_leg (a : BoundedFiniteFieldGrading A.X) (s : Finset (vectors X)) :
    colimit.ι (stages X ⋙ maps A) s ≫ (comparisonIso X a).hom =
      FiberCone.push k A (inc X s) := by
  rw [← maps_push]
  exact colimit.ι_desc ((maps A).mapCocone (splitCocone X)) s

def act (f : A ⟶ B) : maps B ⟶ maps A :=
  whiskerRight (whiskerRight ((mappingBifunctor k).map f.op) tr) Abelian.DoldKan.Γ

theorem act_app (f : A ⟶ B) :
    (act f).app X = MappingFiber.restrict k X f :=
  (MappingFiber.restrict_eq k X f).symm

theorem natural (a : BoundedFiniteFieldGrading A.X) (b : BoundedFiniteFieldGrading B.X)
    (f : A ⟶ B) :
    colimMap (whiskerLeft (stages X) (act f)) ≫ (comparisonIso X a).hom =
      (comparisonIso X b).hom ≫ MappingFiber.restrict k (model X) f := by
  apply colimit.hom_ext
  intro s
  rw [ι_colimMap_assoc,comparison_leg,← assoc,comparison_leg,← maps_push,← maps_push,← act_app]
  exact ((act f).naturality (inc X s)).symm

/-- A perfect source has a bounded split representative. -/
def perfectColimit (a : PerfectNerve.Good A) :
    IsColimit ((maps (model A)).mapCocone (splitCocone X)) :=
  moduleColimit X (A := model A) a

end Mapping
end GLCFoundations.FieldStages
