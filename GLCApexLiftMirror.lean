import GLCApexLiftSlice

/-! # Reflect the left mapping space and apply signed parameter reversal -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath

abbrev H := mappingModule k (model X) T
abbrev LMap := Cylinder.Mapped (X := ambient k) (point (model X)) (point T)
abbrev OE := Right.hom (op T) (op (model X))
abbrev oppositeIso : Cylinder.Inc (X := ambient k) (point (model X)) (point T) ≅ OE T X :=
  Reflection.mapsIso (Reflection.nerveIso (Ch k)) (Reflection.opposite_point T)
    (Reflection.opposite_point (model X))

abbrev reflectIso : Cylinder.Inc (X := ambient k) (point (model X)) (point T) ≅
    SSet.uliftFunctor.{u+1}.obj (Right.flags (BK.whole T X)) :=
  oppositeIso T X ≪≫ flagsIso (op T) (op (model X))

def flagAt (z : (LMap T X).obj t) :=
  (reflectIso T X).hom.app t (Cylinder.write _ _ z)

theorem flagAt_map (z : (LMap T X).obj t) (φ : t ⟶ s) :
    flagAt T X ((LMap T X).map φ z) =
      (SSet.uliftFunctor.{u+1}.obj (Right.flags (BK.whole T X))).map
        (Cylinder.revMap φ) (flagAt T X z) := by
  rw [flagAt,Cylinder.write_map]
  exact congrFun ((reflectIso T X).hom.naturality _) _

abbrev unfoldMap := (reflectIso T X).hom ≫
  SSet.uliftFunctor.{u+1}.map (Integration.retract (H T X))
abbrev foldMap := SSet.uliftFunctor.{u+1}.map (Right.embed (BK.whole T X)) ≫
  (reflectIso T X).inv

def decode : LMap T X ⟶ Sweep.maps T X where
  app t z := ULift.up (((orient (H T X)).app t).hom
    ((unfoldMap T X).app t (Cylinder.write _ _ z)).down)
  naturality := by
    intro t s φ
    funext z
    refine congrArg ULift.up ?_
    change ((orient (H T X)).app s).hom ((unfoldMap T X).app s
      (Cylinder.write _ _ ((LMap T X).map φ z))).down = _
    rw [Cylinder.write_map,FunctorToTypes.naturality]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((orient (H T X)).naturality φ)) _

def encode : Sweep.maps T X ⟶ LMap T X where
  app t z := Cylinder.read _ _ ((foldMap T X).app t
    (ULift.up (((undo (H T X)).app t).hom z.down)))
  naturality := by
    intro t s φ
    funext z
    let y := (foldMap T X).app t (ULift.up (((undo (H T X)).app t).hom z.down))
    refine Eq.trans ?_ ((Cylinder.read_map _ _ (Cylinder.revMap φ) y).trans (by
      rw [show Cylinder.revMap (Cylinder.revMap φ) = φ from
        congrArg Quiver.Hom.op (Span.turn_turn (arr φ.unop))];rfl))
    unfold y
    rw [← FunctorToTypes.naturality]
    exact congrArg (fun w => Cylinder.read _ _ ((foldMap T X).app s (ULift.up w)))
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((undo (H T X)).naturality φ)) z.down)

end GLCFoundations.FieldStages.Weights.Transport
