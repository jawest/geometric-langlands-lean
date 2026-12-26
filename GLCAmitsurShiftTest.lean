import GLCAmitsurShiftNormalized
import GLCAmitsurRoofTest
import Mathlib.Data.ZMod.Basic

/-! The nonsplit Gaussian cover over ℤ. Reduction mod two gives a genuine
order-two normalized class. A shifted line detects the missing degree −1
term if one drops the target hypothesis. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open GLCAmitsurRoof GLCAmitsurRoofTest GLCAmitsurShift
namespace GLCAmitsurShiftTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] HasDerivedCategory.standard line_projective twice_mono

abbrev two := ModuleCat.of ℤ (ZMod 2)
def reduce : line ⟶ two := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 2) 1)

theorem reduce_ne : reduce ≠ 0 := by
  intro h
  have e := congrArg (fun f : line ⟶ two => f (1:ℤ)) h
  change (1 : ℤ) • (1 : ZMod 2) = 0 at e
  rw [one_smul] at e
  exact one_ne_zero e

theorem killed : twice ≫ reduce = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((2:ℤ) * x) • (1:ZMod 2) = 0
  rw [mul_smul, zsmul_eq_mul, Int.cast_ofNat, show (2:ZMod 2) = 0 by decide, zero_mul]

theorem doubled : reduce + reduce = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x • (1:ZMod 2) + x • (1:ZMod 2) = 0
  rw [← smul_add, show (1:ZMod 2) + 1 = 0 by decide, smul_zero]

abbrev R : ZCh ℤ := (single _ (ComplexShape.up ℤ) 0).obj two
theorem belowR : IsZero (R.X (-1)) := isZero_single_obj_X _ _ _ _ (by decide)

def slot : slots twice R :=
  ⟨reduce ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 two).inv, by
    constructor
    · rw [← Category.assoc, killed, zero_comp]
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 two 1 (by decide)).eq_of_tgt _ _⟩

theorem slot_live : slot ≠ 0 := by
  intro h
  have e := congrArg Subtype.val h
  let i := singleObjXSelf (ComplexShape.up ℤ) 0 two
  change reduce ≫ i.inv = 0 at e
  exact reduce_ne ((cancel_mono i.inv).mp (e.trans zero_comp.symm))

theorem slot_twice : slot + slot = 0 := by
  apply Subtype.ext
  let i := singleObjXSelf (ComplexShape.up ℤ) 0 two
  change reduce ≫ i.inv + reduce ≫ i.inv = 0
  rw [← Preadditive.add_comp, doubled, zero_comp]

def generator : (normalized twice R B).homology 1 :=
  (firstSlots twice R coeff coeff_one).symm slot

theorem generator_live : generator ≠ 0 :=
  (map_ne_zero_iff _ (firstSlots twice R coeff coeff_one).symm.injective).mpr slot_live

theorem generator_twice : generator + generator = 0 := by
  rw [generator, ← map_add, slot_twice, map_zero]

def fraction : Q.obj source ⟶ (Q.obj R)⟦(-1:ℤ)⟧ :=
  (denominatorIso twice).inv ≫ Q.map (liftSlot twice R slot) ≫
    ((Q.commShiftIso (-1:ℤ)).app R).hom

theorem computes : firstDerived twice R coeff coeff_one belowR generator = fraction :=
  first_apply twice R coeff coeff_one belowR slot

theorem order_two : fraction ≠ 0 ∧ fraction + fraction = 0 := by
  rw [← computes]
  exact ⟨(map_ne_zero_iff _ (firstDerived twice R coeff coeff_one belowR).injective).mpr
    generator_live, by rw [← map_add, generator_twice, map_zero]⟩

/-- The target term omitted by nonnegative restriction really matters.
Here the normalized group vanishes but the shifted derived group does not. -/
abbrev lost := target⟦(1:ℤ)⟧

theorem lost_zero (x : (normalized twice lost B).homology 1) : x = 0 := by
  apply (firstSlots twice lost coeff coeff_one).injective
  apply Subtype.ext
  have z : IsZero (lost.X 0) :=
    isZero_single_obj_X (ComplexShape.up ℤ) 0 line 1 (by decide)
  exact z.eq_of_tgt _ _

def unshift : (Q.obj lost)⟦(-1:ℤ)⟧ ≅ Q.obj target :=
  ((Q.commShiftIso (-1:ℤ)).app lost).symm ≪≫ Q.mapIso (shiftShiftNeg target (1:ℤ))

theorem lost_live : roof ≫ unshift.inv ≠ 0 := by
  intro h
  exact roof_ne_zero ((cancel_mono unshift.inv).mp (h.trans zero_comp.symm))

theorem cannot_drop :
    IsEmpty (((normalized twice lost B).homology 1) ≃
      (Q.obj source ⟶ (Q.obj lost)⟦(-1:ℤ)⟧)) := by
  refine ⟨fun e => lost_live ?_⟩
  apply e.symm.injective
  exact (lost_zero _).trans (lost_zero _).symm

end
end GLCAmitsurShiftTest
