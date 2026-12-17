import GLCProjectiveDualFrames
import GLCProjectiveDualSheaf
import GLCProjectiveEffectiveGlobal

/-! The transported operators on every affine open. In Kähler coordinates their values on regular numerators are ds plus the potential times s. -/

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
local notation "M" => ModuleCat.of A (Ω[A⁄K])
local notation "N" => ModuleCat.of B (Ω[B⁄K])
local notation "O₀" => ModuleCat.of A A
local notation "O₁" => ModuleCat.of B B
local notation "V" => Spec (CommRingCat.of A)
local notation "W" => Spec (CommRingCat.of B)

def chartIsoK (i : Side.{u}) : tilde O₀ ≅ tilde M :=
  realize («M» := M) (chartFrame k i)

def commonIsoK : tilde O₁ ≅ tilde N :=
  realize («M» := N) (overlapFrame k)

variable {k} {b : Bool} (x : Line k .geometric b)

def chartK (i : Side.{u}) (U : (V).Opens) (s : Sec (tilde O₀) U) : Sec (tilde M) U :=
  (chartIsoK k i).hom.val.app (op U) ((chartOp x i).app U s)

def commonK (U : (W).Opens) (s : Sec (tilde O₁) U) : Sec (tilde N) U :=
  (commonIsoK k).hom.val.app (op U) ((commonOp x).app U s)

theorem chart_numerator (i : Side.{u}) (U : (V).Opens) (s : A) :
    chartK x i U (numerator O₀ U s) =
      numerator M U (D K A s + s • (chartFrame k i).symm (coeff x i)) := by
  rw [chartK, chartOp, local_num, chartIsoK, realize_num]
  apply congrArg (numerator M U)
  apply (chartFrame k i).injective
  rw [LinearEquiv.apply_symm_apply, map_add, chart_D, map_smul,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_comm]

theorem common_numerator (U : (W).Opens) (s : B) :
    commonK x U (numerator O₁ U s) =
      numerator N U (D K B s + s • (overlapFrame k).symm (targetCoeff x)) := by
  rw [commonK, commonOp, local_num, commonIsoK, realize_num]
  apply congrArg (numerator N U)
  apply (overlapFrame k).injective
  rw [LinearEquiv.apply_symm_apply, map_add, overlap_D, map_smul,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_comm]

theorem chart_leibniz (i : Side.{u}) (U : (V).Opens) (a : Γ(V,U)) (s : Sec (tilde O₀) U) :
    chartK x i U (a • s) =
      scalarD (relative (RegularDR.chartDer k i)) U a •
      (chartIsoK k i).hom.val.app (op U) s + a • chartK x i U s := by
  rw [chartK, chartK, chartOp, leibniz]
  exact ((chartIsoK k i).hom.val.app (op U)).hom.map_add _ _ |>.trans
    (congrArg₂ (· + ·) (map_smul ((chartIsoK k i).hom.val.app (op U)).hom _ _)
      (map_smul ((chartIsoK k i).hom.val.app (op U)).hom _ _))

end
end GLC1.ProjectiveLine.DualForms
