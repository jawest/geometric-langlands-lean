import GLCApexLiftContract

/-! # Left and right representatives of an enriched vertex agree -/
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
open Span.Under (Malcev pathFiber pairPath pathMap baseMap pairPath_base pairPath_run path_ext)
open ConeTrack (rightIso rightDeformation intoRight fromRight intoRight_fromRight)

def turnVertex (u : (Sweep.outgoing T X) _⦋0⦌) : (LMap T X) _⦋0⦌ :=
  ⟨⟨u.val, (source_zero _).trans (start_zero u)⟩,
    (target_zero u).trans (point_zero _).symm⟩

theorem turn_flag (u : (Sweep.outgoing T X) _⦋0⦌) :
    (flagAt T X (turnVertex T X u)).down = Right.read (X := model X) (Y := T) u := by
  apply Family.ext
  funext i
  have r : i = Corner.first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  subst i
  apply NatTrans.ext
  funext t w
  have h : Reflection.mirror w = w := by
    apply flags_ext
    intro r
    ext x
    have e (y : V.{u} 1) : y = old (Corner.first 0) ∨ y = endPt 0 := by
      obtain ⟨y⟩ := y
      fin_cases y
      · exact .inl rfl
      exact .inr rfl
    constructor
    · intro _
      rcases e x with rfl|rfl
      · exact (w.obj r).left
      exact (w.obj r).right
    intro _
    rcases e x with rfl|rfl
    · exact ((Reflection.mirror w).obj r).left
    exact ((Reflection.mirror w).obj r).right
  have l := Right.obj_old (X := model X) (Y := T) u (Corner.first 0)
  have r := Right.obj_end (X := model X) (Y := T) u
  exact (move_op l r ((u.val.map _ _).app t (Reflection.mirror w))).trans
    (congrArg (fun z => Right.move l r ((u.val.map _ _).app t z)) h)

theorem turn_ins (b : (Sweep.maps T X) _⦋0⦌) :
    turnVertex T X ((ins T X).app _ b) = (encode T X).app _ b := by
  have h : Function.Injective (fun z : (LMap T X) _⦋0⦌ => (flagAt T X z).down) := by
    intro x y e
    have g : Cylinder.write _ _ x = Cylinder.write _ _ y :=
      Function.LeftInverse.injective (show Function.LeftInverse ((reflectIso T X).inv.app (op ⦋0⦌))
        ((reflectIso T X).hom.app (op ⦋0⦌)) from fun z =>
          congrFun (NatTrans.congr_app (reflectIso T X).hom_inv_id _) z) (ULift.ext _ _ e)
    exact congrArg (Cylinder.read _ _) g
  apply h
  dsimp only
  erw [turn_flag,encode_read T X b.down]
  have g : ((undo (H T X)).app (op ⦋0⦌)).hom b.down = b.down := by
    change ((orient (oppositeModule (H T X))).app _).hom _ = _
    rw [orient_zero];rfl
  rw [g]
  exact Right.read_write _

end GLCFoundations.FieldStages.Weights.Transport
