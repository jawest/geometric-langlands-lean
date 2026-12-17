import GLCApexLiftExtension

/-! # Deform a reflected left map to its integrated representative -/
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

def reverseH := Prism.transfer (Integration.retract (H T X)) (reflectIso T X)

def shrink : LMap T X ⊗ I ⟶ LMap T X where
  app t z := Cylinder.read _ _ ((reverseH T X).app t
    (Cylinder.write _ _ z.1,Cylinder.revTime z.2))
  naturality := by
    intro t s φ
    funext z
    change Cylinder.read _ _ ((reverseH T X).app s
      (Cylinder.write _ _ ((LMap T X).map φ z.1),Cylinder.revTime (I.map φ z.2))) = _
    rw [Cylinder.write_map,Cylinder.revTime_map]
    refine (congrArg (Cylinder.read _ _) (congrFun ((reverseH T X).naturality (Cylinder.revMap φ))
      (Cylinder.write _ _ z.1,Cylinder.revTime z.2))).trans ((Cylinder.read_map _ _ _ _).trans ?_)
    rw [show Cylinder.revMap (Cylinder.revMap φ) = φ from
      congrArg Quiver.Hom.op (Span.turn_turn (arr φ.unop))]
    rfl

theorem shrink_zero : endpoint _ 0 ≫ shrink T X = 𝟙 _ := by
  apply NatTrans.ext
  funext t z
  exact congrArg (Cylinder.read _ _) (congrFun (NatTrans.congr_app
    (Prism.transfer_end _ (reflectIso T X) (Integration.embed_retract (H T X))) t)
      (Cylinder.write _ _ z))

theorem shrink_one : endpoint _ 1 ≫ shrink T X = decode T X ≫ encode T X := by
  apply NatTrans.ext
  funext t z
  refine (congrArg (Cylinder.read _ _) (congrFun (NatTrans.congr_app
    (Prism.transfer_start (Integration.retract (H T X)) (reflectIso T X)) t)
      (Cylinder.write _ _ z))).trans ?_
  let y := ((unfoldMap T X).app t (Cylinder.write _ _ z)).down
  exact congrArg (fun w => Cylinder.read _ _ ((foldMap T X).app t (ULift.up w)))
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (NatTrans.congr_app (Sweep.signed_inverse (H T X)) t)) y).symm

theorem encode_read (x : (BK.whole T X) _⦋n⦌) :
    (flagAt T X ((encode T X).app (op ⦋n⦌) (ULift.up x))).down =
      (Right.embed (BK.whole T X)).app _ (((undo (H T X)).app _).hom x) :=
  congrArg ULift.down (congrFun (NatTrans.congr_app (reflectIso T X).inv_hom_id (op ⦋n⦌))
    (ULift.up ((Right.embed (BK.whole T X)).app _ (((undo (H T X)).app _).hom x))))

end GLCFoundations.FieldStages.Weights.Transport
