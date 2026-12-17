import GLCProjectiveCupQuotient
import GLCProjectiveCupGrading
import GLCProjectiveCupSign
import GLCProjectiveZeroUnit

/-! Identify the additive groups with the existing pointwise calculation. The multiplication here belongs to this signed model. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cup
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "L" => LaurentPolynomial k
local notation "H" => TrivSqZeroExt k k

open RegularDR (group)
attribute [local instance] HasDerivedCategory.standard

def unpack : H ≃+ (k × k) where
  toFun x := (x.fst, x.snd)
  invFun x := (x.1, x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def toGroups : Cohomology k ≃+ (group k 0 × group k 2) :=
  ((classify k).toAddEquiv.trans (unpack k)).trans
    ((RegularDR.evaluation k).symm.addCommGroupIsoToAddEquiv.prodCongr
      (RegularDR.residue k).symm.addCommGroupIsoToAddEquiv)

theorem read_groups (x : Cohomology k) :
    ((RegularDR.evaluation k).hom (toGroups k x).1,
      (RegularDR.residue k).hom (toGroups k x).2) =
    ((classify k x).fst, (classify k x).snd) :=
  Prod.ext (CategoryTheory.congr_fun (RegularDR.evaluation k).inv_hom_id (classify k x).fst)
    (CategoryTheory.congr_fun (RegularDR.residue k).inv_hom_id (classify k x).snd)

theorem compare_product (x y : Cohomology k) :
    let a := classify k x
    let b := classify k y
    ((RegularDR.evaluation k).hom (toGroups k (times k x y)).1,
     (RegularDR.residue k).hom (toGroups k (times k x y)).2) =
      (a.fst * b.fst, a.fst * b.snd + a.snd * b.fst) := by
  rw [read_groups, classify_times]
  rfl

theorem compare_generator : (toGroups k (generator k)).2 = RegularDR.logarithm k := by
  apply (RegularDR.residue k).addCommGroupIsoToAddEquiv.injective
  change (RegularDR.residue k).hom _ = (RegularDR.residue k).hom _
  rw [RegularDR.residue_logarithm]
  have h := congrArg Prod.snd (read_groups k (generator k))
  rw [generator_read] at h
  exact h

theorem compare_top (x : Cycles k) :
    (toGroups k (Submodule.Quotient.mk x)).2 = RegularDR.classOf k x.val.2.2 := by
  apply (RegularDR.residue k).addCommGroupIsoToAddEquiv.injective
  change (RegularDR.residue k).hom _ = (RegularDR.residue k).hom _
  rw [RegularDR.residue_class]
  exact congrArg Prod.snd (read_groups k (Submodule.Quotient.mk x))

theorem sign_asymmetry :
    d k (chartX k) ≠ 0 ∧
    cup k (d k (chartX k)) (inverseX k) ≠ cup k (inverseX k) (d k (chartX k)) ∧
    cup k (d k (chartX k)) (inverseX k) + cup k (chartX k) (d k (inverseX k)) = 0 := by
  rw [boundary_left, boundary_right, derivative_term, neg_add_cancel]
  exact ⟨boundary_ne k, neg_ne_zero.mpr (logForm_ne k), rfl⟩

end
end GLC1.ProjectiveLine.Cup
