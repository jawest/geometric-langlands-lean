import GLCApexLiftAffine

/-! # Lift a prescribed path through the split projection on right maps -/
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

variable (v : (fiber T X) _⦋0⦌)
abbrev outMap := Sweep.toCocones T X
abbrev j := strictFamily T X
abbrev top := Span.Under.baseMap (outMap T X) v
abbrev thin := Span.Under.baseMap (j T X) v

def forget : pathsAt T X v ⟶ small T X v :=
  pullback.lift (top T X v ≫ red T X) (pullback.snd _ _) (by
    rw [Category.assoc]; exact pullback.condition (f := outMap T X))

theorem forget_top : forget T X v ≫ thin T X v = top T X v ≫ red T X :=
  pullback.lift_fst _ _ _

variable {B : SSet.{u+1}} (a : B ⟶ Sweep.outgoing T X) (f : B ⟶ small T X v)

def adjust := (onRight T X).combine a (a ≫ red T X ≫ ins T X) (f ≫ thin T X v ≫ ins T X)

theorem adjusted : adjust T X v a f ≫ red T X = f ≫ thin T X v := by
  have e : ins T X ≫ red T X = 𝟙 _ := intoRight_fromRight k _ _
  have h : a ≫ red T X = (a ≫ red T X ≫ ins T X) ≫ red T X := by
    simp only [Category.assoc,e,Category.comp_id]
  apply NatTrans.ext
  funext t x
  exact (from_op T X (a.app t x) ((a ≫ red T X ≫ ins T X).app t x)
    ((f ≫ thin T X v ≫ ins T X).app t x) (congrFun (NatTrans.congr_app h t) x)).trans
      (congrFun (NatTrans.congr_app e t) ((f ≫ thin T X v).app t x))

def rectify : B ⟶ pathsAt T X v :=
  pullback.lift (adjust T X v a f) (f ≫ pullback.snd _ _) (by
    change _ ≫ red T X ≫ j T X = _
    rw [← Category.assoc,adjusted,Category.assoc,Category.assoc]
    exact congrArg (f ≫ ·) (pullback.condition (f := j T X) (g := Span.Under.finalValue v)))

theorem rect_top : rectify T X v a f ≫ top T X v = adjust T X v a f := pullback.lift_fst _ _ _
theorem rect_forget : rectify T X v a f ≫ forget T X v = f := by
  apply pullback.hom_ext
  · change _ ≫ thin T X v = _
    rw [Category.assoc,forget_top,← Category.assoc,rect_top,adjusted]
  rw [Category.assoc,forget,pullback.lift_snd,rectify,pullback.lift_snd]

end GLCFoundations.FieldStages.Weights.Transport
