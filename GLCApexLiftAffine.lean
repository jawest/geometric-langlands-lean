import GLCApexLiftSplit

/-! # Transport subtraction on flags to right maps and integrate -/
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

open Sweep.Linear (Fam sub integral integral_sub)
abbrev flagModel := SSet.uliftFunctor.{u+1}.obj (flags (BK.whole T X))

def onFlags : Malcev (flagModel T X) where
  op {t} a b c := ULift.up (sub (n := t.unop.len) (A := H T X) a.down (sub b.down c.down))
  natural _ _ _ _ := rfl
  left {t} x y := by
    apply ULift.ext
    apply Family.ext
    funext i
    apply NatTrans.ext
    funext s a
    let u := (x.down.maps i).app s a
    let w := (y.down.maps i).app s a
    exact sub_sub_cancel (G := (H T X).obj s) u w
  right {t} x y := by
    apply ULift.ext
    apply Family.ext
    funext i
    apply NatTrans.ext
    funext s a
    let u : (H T X).obj s := (x.down.maps i).app s a
    let w : (H T X).obj s := (y.down.maps i).app s a
    change u - (w - w) = u
    rw [sub_self,sub_zero]

def onRight : Malcev (Sweep.outgoing T X) :=
  FiberCone.Cospan.Terminal.transportMalcev (rightIso k T (model X)) (onFlags T X)

abbrev red := fromRight k (model X) T
abbrev ins := intoRight k (model X) T

theorem from_op (x y z : (Sweep.outgoing T X).obj t)
    (h : (red T X).app t x = (red T X).app t y) :
    (red T X).app t ((onRight T X).op x y z) = (red T X).app t z := by
  let e := rightIso k T (model X)
  let a : Fam (H T X) t.unop.len := (e.hom.app t x).down
  let b : Fam (H T X) t.unop.len := (e.hom.app t y).down
  let c : Fam (H T X) t.unop.len := (e.hom.app t z).down
  let u := (onFlags T X).op (e.hom.app t x) (e.hom.app t y) (e.hom.app t z)
  have hu : e.hom.app t ((onRight T X).op x y z) = u :=
    congrFun (NatTrans.congr_app e.inv_hom_id t) u
  have g : integral a = integral b := congrArg ULift.down h
  let v := SSet.uliftFunctor.{u+1}.map (Integration.retract (H T X))
  change v.app t (e.hom.app t ((onRight T X).op x y z)) = _
  rw [hu]
  apply ULift.ext
  change integral (sub a (sub b c)) = integral c
  rw [integral_sub,integral_sub,g,sub_sub_cancel]

end GLCFoundations.FieldStages.Weights.Transport
