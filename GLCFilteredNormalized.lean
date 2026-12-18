import GLCFilteredMapping
import GLCFilteredDescent
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] [IsFiltered J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}

open Opposite
open CategoryTheory.Abelian.DoldKan (N)
open FieldStages.Weights.Telescope.Compact (push)
variable (D) (n : ℕ)

abbrev maps (A : Ch k) := (curry.obj (simplicialMapping (A := ModuleCat.{u} k) k)).obj (op A)
abbrev spaces (A : Ch k) := D ⋙ maps A
abbrev effect {R S : SimplicialObject (ModuleCat.{u} k)} (g : R ⟶ S) :=
  homologyMap (N.map g) n

abbrev normalizedCone (A : Ch k) : Cocone (diagram D n A) :=
  (hom k (ComplexShape.down ℕ) n).mapCocone
    (N.mapCocone (colimit.cocone (spaces D A)))

def normalizedColimit (A : Ch k) : IsColimit (normalizedCone D n A) := by
  letI : (N (A := ModuleCat.{u} k)).IsEquivalence :=
    inferInstanceAs (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).functor.IsEquivalence
  exact homologyColimit (isColimitOfPreserves N (colimit.isColimit (spaces D A))) n

def comparisonMap (A : Ch k) : colimit (spaces D A) ⟶ (maps A).obj (point D) :=
  colimit.desc _ ((maps A).mapCocone (colimit.cocone D))

omit [IsFiltered J] in
theorem effect_leg (A : Ch k) (i : J) :
    effect n (colimit.ι (spaces D A) i) ≫ effect n (comparisonMap D A) = push n A (leg D i) := by
  rw [effect,effect,← homologyMap_comp,← N.map_comp,comparisonMap,colimit.ι_desc]
  rfl

def normalizedIso (a : PerfectNerve.Good A) :
    (N.obj (colimit (spaces D A))).homology n ≅ mappingHomology k n A (point D) :=
  (normalizedColimit D n A).coconePointUniqueUpToIso (mapping_colimit D n a)

theorem normalized_hom (a : PerfectNerve.Good A) :
    (normalizedIso D n a).hom = effect n (comparisonMap D A) := by
  apply (normalizedColimit D n A).hom_ext
  intro i
  exact ((normalizedColimit D n A).fac (cone D n A) i).trans (effect_leg D n A i).symm

theorem normalized_quasiIso (a : PerfectNerve.Good A) : QuasiIso (N.map (comparisonMap D A)) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (effect i (comparisonMap D A))
  rw [← normalized_hom D i a]
  infer_instance

end GLCFoundations.FilteredField
