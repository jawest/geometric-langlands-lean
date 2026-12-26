import GLCRelativeProduct

/-! Postcomposition at the level of actual right simplices, based
classes, and the loop operation. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RightLoop
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CoherentNerve.Right ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}

open FieldStages.Weights.Telescope.Compact (push)

def send (b : X ⟶ Y) (x : Loops A X) : Loops A Y :=
  encode (mapBasedEdge (M A X) (FiberCone.push k A b) (decode x))

theorem send_val (b : X ⟶ Y) (x : Loops A X) :
    (send b x).val = (FiberCone.rightPush k A b).app (op ⦋1⦌) x.val := by
  letI := mappingSimplicialCategory (A:=ModuleCat.{u} k) k
  have h : get 1 ((FiberCone.rightPush k A b).app (op ⦋1⦌) x.val) =
      ((FiberCone.push k A b).app (op ⦋1⦌)).hom (get 1 x.val) :=
    congrArg ULift.down (congrFun (NatTrans.congr_app (fromRight_natural k A X
      (FiberCone.push k A b)) (op ⦋1⦌)) x.val)
  exact (congrArg (put 1) h.symm).trans (put_get_edge _)

theorem send_unit (b : X ⟶ Y) : send b (unit A X) = unit A Y := by
  rw [unit,send,decode_encode,map_zero,unit]

theorem send_cls (b : X ⟶ Y) (x : Loops A X) :
    cls (send b x) = (push 1 A b).hom (cls x) := by
  rw [cls,send,decode_encode]
  exact (edgeClass_naturality (M A X) (Y:=M A Y) (FiberCone.push k A b) (decode x)).symm

def induced (b : X ⟶ Y) : Classes A X → Classes A Y :=
  Quotient.map (send b) (by
    intro x y h
    apply (based_iff _ _).mpr
    rw [send_cls,send_cls,(based_iff x y).mp h])

theorem natural (b : X ⟶ Y) (x : Classes A X) :
    classify A Y (induced b x) = (push 1 A b).hom (classify A X x) := by
  induction x using Quotient.inductionOn with | _ x =>
  exact send_cls b x

theorem respects (b : X ⟶ Y) (x y : Classes A X) :
    induced b (concat x y) = concat (induced b x) (induced b y) := by
  apply (classify A Y).injective
  rw [natural,concat,concat,Equiv.apply_symm_apply,Equiv.apply_symm_apply,natural,natural,map_add]

theorem post_triangle (b : X ⟶ Y) {x y z : Loops A X} (h : Triangle y z x) :
    Triangle (send b y) (send b z) (send b x) := by
  rw [product,send_cls,send_cls,send_cls,← map_add,(product x y z).mp h]

end GLCFoundations.FilteredField.RightLoop
