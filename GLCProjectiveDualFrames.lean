import GLCProjectiveDualLift
import GLCProjectiveDualPull

/-! The polynomial frames are dX and −dY. On the Laurent ring the frame is dX. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.DualForms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KaehlerDifferential
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))

def unsigned : Ω[A⁄K] ≃ₗ[A] A :=
  lifted (polynomialEquiv k) X (by rw [polynomialEquiv_D, derivative_X])

def chartFrame : Side.{u} → (Ω[A⁄K] ≃ₗ[A] A)
  | .zero => unsigned k
  | .infinity => (unsigned k).trans (LinearEquiv.neg A)

def overlapFrame : Ω[B⁄K] ≃ₗ[B] B :=
  lifted (Forms.laurentFrame k) (T 1) (Forms.laurentFrame_dX k)

theorem chart_D (i : Side.{u}) (a : A) :
    chartFrame k i (D K A a) = relative (RegularDR.chartDer k i) a := by
  have h : unsigned k (D K A a) = relative (RegularDR.chartDer k Side.zero) a :=
    lifted_D (polynomialEquiv k) X (by rw [polynomialEquiv_D, derivative_X]) a
  cases i
  · exact h
  · change -(unsigned k (D K A a)) = _
    rw [h]
    rfl

theorem overlap_D (a : B) :
    overlapFrame k (D K B a) = relative (Cup.deriv k) a :=
  lifted_D (Forms.laurentFrame k) _ (Forms.laurentFrame_dX k) a

theorem zero_frame : (chartFrame k Side.zero).symm 1 = D K A (coord k) :=
  one_smul A (D K A (coord k))

theorem infinity_frame : (chartFrame k Side.infinity).symm 1 = -D K A (coord k) := by
  change (-1 : A) • D K A (coord k) = _
  rw [neg_smul, one_smul]

theorem common_frame : (overlapFrame k).symm 1 = D K B (t k 1) :=
  one_smul B (D K B (t k 1))

theorem epsilon_coord :
    D K A (tiny 1 * coord k) = (tiny 1 : A) • D K A (coord k) := by
  rw [Derivation.leibniz, D_eps, smul_zero, add_zero]

theorem epsilon_nonzero : D K A (tiny 1 * coord k) ≠ 0 := by
  rw [epsilon_coord, ← zero_frame]
  intro h
  have a := congrArg (chartFrame k Side.zero) h
  rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, map_zero] at a
  exact one_ne_zero (show (1 : k[X]) = 0 from congrArg TrivSqZeroExt.snd a)

theorem rational_epsilon :
    D (DualNumber ℚ) (DualNumber ℚ[X]) (tiny 1) = 0 ∧
    D (DualNumber ℚ) (DualNumber ℚ[X]) (tiny 1 * coord ℚ) ≠ 0 :=
  ⟨D_eps ℚ ℚ[X],epsilon_nonzero ℚ⟩

end
end GLC1.ProjectiveLine.DualForms
