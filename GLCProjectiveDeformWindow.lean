import GLCProjectiveDeformGauge
import GLCProjectiveRigidWindow
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-! The linearized deformation complex and its signed chain isomorphism. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Linearized
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Sections Cech DeRham
variable (k : Type u) [Field k]

open Cartier.Augmentation

def extend {C : Type*} [Category C] [Abelian C] {S T : ShortComplex C}
    (e : S ≅ T) : window S ≅ window T where
  hom := chain e.hom
  inv := chain e.inv
  hom_inv_id := Rigid.retract e.inv e.hom e.hom_inv_id
  inv_hom_id := Rigid.retract e.hom e.inv e.inv_hom_id

abbrev raw := window (presentation k)
def tangent := (raw k)⟦(1 : ℤ)⟧

theorem d_gauge (g : Pairs k) : ((tangent k).d (-1) 0).hom g = gauge k g := by
  change (Int.negOnePow 1 • (raw k).d 0 1).hom g = _
  rw [show (raw k).d 0 1 = (presentation k).f from CochainComplex.of_d _ _ _ 0,
    Int.negOnePow_one, Units.neg_smul, one_smul]
  exact neg_neg _

theorem d_defect (s : Variations k) : ((tangent k).d 0 1).hom s = defect k s := by
  change (Int.negOnePow 1 • (raw k).d 1 2).hom s = _
  rw [show (raw k).d 1 2 = (presentation k).g from CochainComplex.of_d _ _ _ 1,
    Int.negOnePow_one, Units.neg_smul, one_smul]
  exact neg_neg _

def comparison : tangent k ≅ (window (DeRham.total k))⟦(1 : ℤ)⟧ :=
  (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso (extend (toTotal k))

theorem on_gauge (g : Pairs k) : ((comparison k).hom.f (-1)).hom g = g := rfl

theorem on_variations (s : Variations k) :
    ((comparison k).hom.f 0).hom s = (-s.2,-s.1) := rfl

theorem on_defect (w : Intersection k) : ((comparison k).hom.f 1).hom w = w := rfl

theorem negative_dX :
    overlapCoordinate k (((tangent k).d 0 1).hom
      (0,(overlapCoordinate k).symm (LaurentPolynomial.T 1))) = -1 := by
  rw [d_defect]
  change overlapCoordinate k (sectionDifference k (-2) 0 -
    overlapD k ((overlapCoordinate k).symm (LaurentPolynomial.T 1))) = _
  simp only [map_zero, zero_sub, map_neg, DeRham.overlapD_apply,
    LinearEquiv.apply_symm_apply, Forms.laurentFrame_dX]

end
end GLC1.ProjectiveLine.Linearized
