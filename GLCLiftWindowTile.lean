import GLCLiftWindowGrid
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

abbrev row (H : Box J ⟶ S) (b : Fin 2) : shape J ⟶ S := endpoint _ b ≫ H

variable (H : Box J ⟶ S) (b : ⦋n⦌ ⟶ ⦋1⦌) {i : J}

def tile (y : ComposableArrows J n) (l : i ≤ y.obj 0) : U (row H 0) i _⦋n⦌ where
  tip := H.app (op ⦋n⦌) (ULift.up y, ULift.up b)
  cells := {
    app t x := H.app _ (paint b (r:=t.unop.len) x.down y l)
    naturality := by
      intro u v θ
      funext x
      let f := Right.arr θ.unop
      have e := two b (r:=u.unop.len) x.down y l
        (((shape (Down i)).map θ x).down) y l f (𝟙 _) (fun _ => rfl) (fun _ => rfl)
      exact (congrArg (H.app _) e.symm).trans
        (FunctorToTypes.naturality _ _ H (both f (𝟙 _)).op _) }
  base := by
    apply NatTrans.ext
    funext t x
    refine (FunctorToTypes.naturality _ _ H (front t.unop.len n).op
      (paint b (r:=t.unop.len) x.down y l)).symm.trans ?_
    apply congrArg (H.app _)
    apply Prod.ext
    · exact ULift.ext _ _ (ComposableArrows.ext (left x.down y)
        (fun _ _ => Subsingleton.elim _ _))
    exact ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun a => left_tint b a)))
  tail := by
    apply NatTrans.ext
    funext t x
    refine (FunctorToTypes.naturality _ _ H (back t.unop.len n).op
      (paint b (r:=t.unop.len) x.down y l)).symm.trans ?_
    apply congrArg (H.app _)
    apply Prod.ext
    · exact ULift.ext _ _ (ComposableArrows.ext (right x.down y)
        (fun _ _ => Subsingleton.elim _ _))
    exact ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun a => right_tint b a)))

theorem lower (y : ComposableArrows J n) {j : J} (e : i ≤ j) (l : j ≤ y.obj 0) :
    (cut (row H 0) e).app _ (tile H b y l) = tile H b y (e.trans l) := by
  apply ConeData.ext rfl
  apply NatTrans.ext
  funext t x
  have r := two b (r:=t.unop.len) (x.down ⋙ into e) y l x.down y (e.trans l)
    (𝟙 ⦋t.unop.len⦌) (𝟙 ⦋n⦌) (fun _ => rfl) (fun _ => rfl)
  rw [both_id,op_id,FunctorToTypes.map_id_apply] at r

theorem pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (y : (shape J) _⦋n⦌)
    (l : i ≤ y.down.obj 0) (k : i ≤ ((shape J).map θ.op y).down.obj 0) :
    tile H (θ ≫ b) (n:=m) ((shape J).map θ.op y).down k =
      (U (row H 0) i).map θ.op (tile H b (n:=n) y.down l) := by
  apply ConeData.ext
  · exact FunctorToTypes.naturality _ _ H θ.op (y,ULift.up b)
  apply NatTrans.ext
  funext t x
  have e := two b (r:=t.unop.len) (n:=n) x.down y.down l x.down
    ((shape J).map θ.op y).down k (𝟙 _) θ (fun _ => rfl) (fun _ => rfl)
  exact (congrArg (H.app _) e.symm).trans
    (FunctorToTypes.naturality _ _ H (both (𝟙 _) θ).op _)

end GLCFoundations.LiftWindow
