import GLCProjectiveDeformWindow
import GLCProjectiveAugmentEvaluate

/-! The shifted comparison after forgetting scalars, with its action on cycle representatives. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Linearized
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Sections Cech DeRham
variable (k : Type u) [Field k]

open Cartier.Augmentation HomologicalComplex

abbrev forgetModules := forget₂ (ModuleCat.{u} k) AddCommGrp.{u}
local notation "F" => forgetModules k
abbrev forgetComplex := (F).mapHomologicalComplex (ComplexShape.up ℤ)
abbrev signedAb := window ((DeRham.total k).map F)

def shiftComparison (n : ℤ) :
    (forgetComplex k).obj ((raw k)⟦n⟧) ≅ (signedAb k)⟦n⟧ :=
  (forgetComplex k).mapIso
    ((CategoryTheory.shiftFunctor _ n).mapIso (extend (toTotal k))) ≪≫
  ((forgetComplex k).commShiftIso n).app (window (DeRham.total k)) ≪≫
  (CategoryTheory.shiftFunctor _ n).mapIso
    (evaluate F (Iso.refl ((DeRham.total k).map F)))

theorem gauge_sign (x : Pairs k) :
    (shiftComparison k 1).hom.f (-1) x = x := rfl

theorem variation_sign (x : Variations k) :
    (shiftComparison k 1).hom.f 0 x = (-x.2, -x.1) := rfl

theorem residue_sign (x : Intersection k) :
    (shiftComparison k 2).hom.f 0 x = x := rfl

def shiftedGroup {K A : CochainComplex AddCommGrp.{u} ℤ} {n : ℤ}
    (e : K ≅ A⟦n⟧) (i j : ℤ) (h : n + i = j) :
    K.homology i ≅ A.homology j :=
  (HomologicalComplex.homologyFunctor AddCommGrp.{u} (ComplexShape.up ℤ) i).mapIso e ≪≫
    (CochainComplex.ShiftSequence.shiftIso AddCommGrp.{u} n i j h).app A

end
end GLC1.ProjectiveLine.Linearized
