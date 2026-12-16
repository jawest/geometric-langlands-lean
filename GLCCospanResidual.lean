import GLCCospanAction
import GLCSpanEncoding

/-! # Lifting the two residual paths of a cone square -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan.Terminal
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open ConeTrack (rightMaps rightIso sumFilm swapTimes)
open ConeTrack.Lift
open scoped ZeroObject

variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f]
abbrev observe : endpointFiber k T f ⊗ I ⟶ underlying (mappingModule k T G) :=
  run (pullback.snd _ _ ≫ incl (mappingModule k T G))

omit [HasHomotopyCofiber f] in
theorem observe_zero : endpoint _ 0 ≫ observe k T f = zeroOn _ _ := by
  rw [observe,run_eval,Category.assoc,EndpointPath.first]
  rfl

omit [HasHomotopyCofiber f] in
theorem observe_end : endpoint _ 1 ≫ observe k T f =
    pullback.fst _ _ ≫ underlyingMap (FiberCone.push k T f) := by
  rw [observe,run_eval,Category.assoc,pullback.condition]

theorem observe_whisker : (coneMap k T f ▷ I) ≫ observe k T f = FiberCone.whisker k T f := by
  rw [observe,← run_pre,← Category.assoc,coneMap_run]

abbrev retract := endpointInverse k T f ≫ coneMap k T f

def vary := swapTimes _ ≫ ((reverseCylinder k T f).hom ▷ I) ≫ observe k T f

def errorPath := diff (mappingModule k T G) (vary k T f)
  (((retract k T f ▷ I) ▷ I) ≫ vary k T f)

theorem retract_twice : retract k T f ≫ retract k T f = retract k T f := by
  rw [retract,Category.assoc,← Category.assoc (coneMap _ _ _),coneMap_inverse,Category.id_comp]

theorem error_start : endpoint _ 0 ≫ errorPath k T f = zeroOn _ _ := by
  have h : endpoint _ 0 ≫ vary k T f = (retract k T f ▷ I) ≫ observe k T f := by
    rw [← (show endpoint _ 0 ≫ (reverseCylinder k T f).hom = retract k T f from
      (reverseCylinder k T f).start)]
    rfl
  rw [errorPath,pre_diff,h,← Category.assoc,
    show endpoint _ 0 ≫ ((retract k T f ▷ I) ▷ I) = (retract k T f ▷ I) ≫ endpoint _ 0 from rfl,
    Category.assoc,h,← Category.assoc,← comp_whiskerRight,retract_twice,diff_self]

def residual := ConeTrack.Lift.lift (linearHomComplex k T G) (errorPath k T f) (error_start k T f)

theorem residual_project : residual k T f ≫ underlyingMap (EndpointPath.projection (linearHomComplex k T G)) =
    diff (mappingModule k T G) (observe k T f) ((endpointInverse k T f ▷ I) ≫ FiberCone.whisker k T f) := by
  have h : endpoint _ 1 ≫ vary k T f = observe k T f := by
    change ((endpoint _ 1 ≫ (reverseCylinder k T f).hom) ▷ I) ≫ observe k T f = _
    rw [(reverseCylinder k T f).finish,id_whiskerRight,Category.id_comp]
  rw [residual,ConeTrack.Lift.project,errorPath,pre_diff,h,← Category.assoc,
    show endpoint _ 1 ≫ ((retract k T f ▷ I) ▷ I) = (retract k T f ▷ I) ≫ endpoint _ 1 from rfl,
    Category.assoc,h,retract,comp_whiskerRight,Category.assoc,observe_whisker]

theorem residual_image : (coneMap k T f ▷ I) ≫ residual k T f =
    zeroOn (PathExtension.paths (linearHomComplex k T G)) _ := by
  apply ConeTrack.Lift.zero
  rw [errorPath,pre_diff,← Category.assoc,← comp_whiskerRight,← comp_whiskerRight,
    retract,← Category.assoc,coneMap_inverse,Category.id_comp,diff_self]
  rfl

set_option maxHeartbeats 800000 in
theorem residual_edge (i : Fin 2) : endpoint _ i ≫ residual k T f =
    zeroOn (PathExtension.paths (linearHomComplex k T G)) _ := by
  apply ConeTrack.Lift.zero
  have h : (endpoint _ i ▷ I) ≫ vary k T f =
      (reverseCylinder k T f).hom ≫ endpoint _ i ≫ observe k T f := rfl
  rw [errorPath,pre_diff,← Category.assoc,← comp_whiskerRight,
    show endpoint _ i ≫ (retract k T f ▷ I) = retract k T f ≫ endpoint _ i from rfl,
    comp_whiskerRight,Category.assoc,h]
  by_cases hi : i = 0
  · subst i
    rw [observe_zero]
    exact diff_self _ (zeroOn _ _)
  have hi1 : i = 1 := by omega
  subst i
  have e : (reverseCylinder k T f).hom ≫ endpoint _ 1 ≫ observe k T f =
      hold _ ≫ pullback.fst _ _ ≫ underlyingMap (FiberCone.push k T f) := by
    rw [observe_end,← Category.assoc,(reverseCylinder k T f).over,Category.assoc]
  rw [e,← Category.assoc (retract k T f ▷ I),
    show (retract k T f ▷ I) ≫ hold _ = hold _ ≫ retract k T f from rfl,
    Category.assoc _ (retract k T f),← Category.assoc (retract k T f),retract,
    Category.assoc (endpointInverse k T f),coneMap_fst,endpointInverse_fst,diff_self]
  rfl

end GLCFoundations.FiberCone.Cospan.Terminal
