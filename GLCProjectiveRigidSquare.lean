import GLCProjectiveRigidWitness
import GLCProjectiveRelativeCompare

/-! Squaring in both coordinates. The same expand and stretch maps define Cartier.Global.power k 2. In the log frame the Jacobian is 2. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Rigid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Polynomial TwoChart DeRham Cech Sections
variable (k : Type u) [Field k]
local notation "δ₀" => sectionDifference k 0
local notation "δ₁" => sectionDifference k (-2)
open Cartier Forms
open LaurentPolynomial (T)
local notation "L₀" => LaurentPolynomial k

theorem euler_square (s : L₀) :
    euler k (stretch k 2 s) = (2 : k) • stretch k 2 (euler k s) := by
  induction s using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, smul_add]
  | C_mul_T n a =>
    simp only [← LaurentPolynomial.smul_eq_C_mul, map_smul, stretch_T, euler_T]
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_ofNat, mul_smul]
    rw [smul_comm a (2 : k)]

def function (i : Side.{u}) : Chart k i →ₗ[k] Chart k i :=
  (chartCoord k i).symm.toLinearMap.comp
    ((expand k 2).toLinearMap.comp (chartCoord k i).toLinearMap)

def form (i : Side.{u}) : Chart k i →ₗ[k] Chart k i :=
  (chartCoord k i).symm.toLinearMap.comp
    (((2 : k) • inverseForm k 2).comp (chartCoord k i).toLinearMap)

def laurent : Intersection k →ₗ[k] Intersection k :=
  (overlapCoordinate k).symm.toLinearMap.comp
    ((stretch k 2).toLinearMap.comp (overlapCoordinate k).toLinearMap)

def logForm : Intersection k →ₗ[k] Intersection k :=
  (readLog k).symm.toLinearMap.comp
    (((2 : k) • (stretch k 2).toLinearMap).comp (readLog k).toLinearMap)

theorem function_read (i : Side.{u}) (s : Chart k i) :
    chartCoord k i (function k i s) = expand k 2 (chartCoord k i s) :=
  (chartCoord k i).apply_symm_apply _

theorem form_read (i : Side.{u}) (s : Chart k i) :
    chartCoord k i (form k i s) = (2 : k) • inverseForm k 2 (chartCoord k i s) :=
  (chartCoord k i).apply_symm_apply _

theorem laurent_read (s : Intersection k) :
    overlapCoordinate k (laurent k s) = stretch k 2 (overlapCoordinate k s) :=
  (overlapCoordinate k).apply_symm_apply _

theorem log_read (s : Intersection k) :
    readLog k (logForm k s) = (2 : k) • stretch k 2 (readLog k s) :=
  (readLog k).apply_symm_apply _

theorem overlap_square (s : Intersection k) :
    overlapD k (laurent k s) = logForm k (overlapD k s) := by
  have h (x : Intersection k) : readLog k (overlapD k x) = euler k (overlapCoordinate k x) :=
    congrArg (logFrame k) (overlapD_apply k x)
  apply (readLog k).injective
  rw [h, laurent_read, log_read, h, euler_square]

theorem origin (s : Chart k Side.zero) :
    (chartCoord k Side.zero (function k Side.zero s)).coeff 0 =
      (chartCoord k Side.zero s).coeff 0 := by
  rw [function_read]
  simpa only [zero_mul] using coeff_expand_mul (R := k) (show 0 < 2 by decide)
    (chartCoord k Side.zero s) 0

theorem log_dlog : logForm k (dlog k) = (2 : k) • dlog k := by
  have e : readLog k (dlog k) = 1 := by
    change overlapCoordinate k ((overlapCoordinate k).symm (T (-1))) * T 1 = _
    rw [LinearEquiv.apply_symm_apply, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero]
  apply (readLog k).injective
  rw [log_read, map_smul, e, map_one]

end
end GLC1.ProjectiveLine.Rigid
