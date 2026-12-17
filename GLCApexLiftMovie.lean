import GLCApexLiftBased

/-! # Correct the path at the chosen center using the affine operation -/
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

abbrev route := (paths_pointed T X v).choose
abbrev atCenter := constant (𝟙_ SSet) (center T X v)
abbrev back := ChosenFiniteProducts.toUnit (pathsAt T X v) ≫ atCenter T X v

theorem based : atCenter T X v ≫ projection T X v = route T X v ≫ top T X v := by
  rw [(paths_pointed T X v).choose_spec.choose_spec.1]
  apply NatTrans.ext
  funext t x
  exact (point_map (projection T X v) (center T X v) t).trans
    ((congrArg (fun z => Cylinder.point z t) (prescribed T X v).choose_spec).trans
      (point_map (Sweep.recover T X ≫ ins T X) v t).symm)

abbrev follow := track T X v ≫ projection T X v ≫ outMap T X
abbrev startPath := run (route T X v ≫ pathMap (outMap T X) v)

theorem startPath_zero : endpoint _ 0 ≫ startPath T X v = Span.Under.fixed v _ := by
  rw [startPath,run_eval,pathMap,Category.assoc,Category.assoc,
    Span.Under.forgetStart,equalizer.condition];rfl
theorem startPath_one : endpoint _ 1 ≫ startPath T X v =
    atCenter T X v ≫ projection T X v ≫ outMap T X := by
  rw [← Category.assoc,based,Category.assoc,startPath,run_eval,pathMap,Category.assoc,Category.assoc]
  exact congrArg (route T X v ≫ ·) pullback.condition.symm

abbrev rootTrack := (atCenter T X v ▷ I) ≫ follow T X v

theorem congr_op {a b c x y z : (fiber T X).obj t} (h : a = x) (g : b = y) (l : c = z) :
    (addition T X).op a b c = (addition T X).op x y z := by rw [h,g,l]

def movie : actual T X v ⊗ I ⟶ fiber T X where
  app t x := (addition T X).op ((follow T X v).app t x)
    ((rootTrack T X v).app t (PUnit.unit,x.2)) ((startPath T X v).app t (PUnit.unit,x.2))
  naturality := by
    intro t s φ
    funext x
    exact (congr_op T X (t := s) (congrFun ((follow T X v).naturality φ) x)
      (congrFun ((rootTrack T X v).naturality φ) (PUnit.unit,x.2))
      (congrFun ((startPath T X v).naturality φ) (PUnit.unit,x.2))).trans
        ((addition T X).natural φ _ _ _)

theorem movie_left : endpoint _ 0 ≫ movie T X v = Span.Under.fixed v _ := by
  have h : endpoint _ 0 ≫ follow T X v = central T X v ≫ projection T X v ≫ outMap T X := by
    rw [follow,← Category.assoc,show endpoint _ 0 ≫ track T X v = central T X v from
      (timed T X v).choose_spec.1]
  apply NatTrans.ext
  funext t x
  change (addition T X).op ((endpoint _ 0 ≫ follow T X v).app t x)
    ((endpoint _ 0 ≫ follow T X v).app t ((atCenter T X v).app t PUnit.unit))
    ((endpoint _ 0 ≫ startPath T X v).app t PUnit.unit) = _
  rw [h,startPath_zero]
  exact (addition T X).left _ _

theorem movie_right : endpoint _ 1 ≫ movie T X v = projection T X v ≫ outMap T X := by
  have h : endpoint _ 1 ≫ follow T X v = projection T X v ≫ outMap T X := by
    rw [follow,← Category.assoc,show endpoint _ 1 ≫ track T X v = 𝟙 _ from
      (timed T X v).choose_spec.2,Category.id_comp]
  apply NatTrans.ext
  funext t x
  change (addition T X).op ((endpoint _ 1 ≫ follow T X v).app t x)
    ((endpoint _ 1 ≫ follow T X v).app t ((atCenter T X v).app t PUnit.unit))
    ((endpoint _ 1 ≫ startPath T X v).app t PUnit.unit) = _
  rw [h,startPath_one]
  exact (addition T X).right _ _

end GLCFoundations.FieldStages.Weights.Transport
