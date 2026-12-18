import GLCProjectiveCotangentUnit
import GLCAffineCartierPatchMaps

/-! Differentiate by applying the actual glued zero-potential connection to a multiple of its unit. Both projections read the signed derivative on every open. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Cotangent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
variable (k : Type u) [Field k]
local notation "B" => LaurentPolynomial (Base k)
local notation "R" => Base k
local notation "A" => (Base k)[X]
local notation "V" => Spec (CommRingCat.of A)
local notation "Z" => space (Base k)
local notation "M₀" => ModuleCat.of A A
local notation "ι" i => chart (Base k) i
local notation "L₀" => glued (line (1 : Bˣ))
local notation "F₀" => glued (form (1 : Bˣ))

open Effective (operation operation_res operation_chart pr localOp scalarD)
open KUniversal (extract extract_op)
local notation "r" => boundary (line (1 : Bˣ))
local notation "s" => boundary (form (1 : Bˣ))

def differentiate (U : (Z).Opens) : Γ(Z,U) →+ Sec F₀ U :=
  (operation r s (pieces k (0,0)) (middle k (0,0)) (covariance k Cubic.trivial) U).comp
    (LinearMap.toSpanSingleton Γ(Z,U) (Sec L₀ U) (unitSection k U)).toAddMonoidHom

theorem unit_res {U W : (Z).Opens} (f : W ⟶ U) :
    (L₀).val.map f.op (unitSection k U) = unitSection k W :=
  GLCAffineCartier.Forms.Patches.twice (N := L₀) (homOfLE (show U ≤ ⊤ from le_top)) f (top_pair k).choose

theorem diff_res {U W : (Z).Opens} (f : W ⟶ U) (a : Γ(Z,U)) :
    differentiate k W ((Z).presheaf.map f.op a) =
      (F₀).val.map f.op (differentiate k U a) := by
  refine Eq.trans ?_ (operation_res r s (pieces k (0,0)) (middle k (0,0))
    (covariance k Cubic.trivial) f (a • unitSection k U))
  have h := (L₀).val.map_smul f.op a (unitSection k U)
  rw [unit_res] at h
  exact congrArg (operation r s (pieces k (0,0)) (middle k (0,0)) (covariance k Cubic.trivial) W) h.symm

def coefficient (i : Side.{u}) (U : (Z).Opens) (a : Sec F₀ U) : Γ(V, chart (Base k) i ⁻¹ᵁ U) :=
  extract (chart (Base k) i ⁻¹ᵁ U) ((pr s i).val.app (op U) a)

theorem read_add (i : Side.{u}) (U : (Z).Opens) (a b : Sec F₀ U) :
    coefficient k i U (a+b) = coefficient k i U a + coefficient k i U b := by
  unfold coefficient
  rw [map_add, map_add]

theorem read_smul (i : Side.{u}) (U : (Z).Opens) (a : Γ(Z,U)) (x : Sec F₀ U) :
    coefficient k i U (a • x) = (ι i).app U a * coefficient k i U x := by
  unfold coefficient
  have h : (pr s i).val.app (op U) (a • x) =
      (ι i).app U a • (show Sec (tilde M₀) (chart (Base k) i ⁻¹ᵁ U) from (pr s i).val.app (op U) x) :=
    ((pr s i).val.app (op U)).hom.map_smul a x
  rw [h, map_smul, smul_eq_mul]

theorem read_d (i : Side.{u}) (U : (Z).Opens) (a : Γ(Z,U)) :
    coefficient k i U (differentiate k U a) =
      scalarD (Cubic.δ k i) (chart (Base k) i ⁻¹ᵁ U) ((ι i).app U a) := by
  have h : (pr r i).val.app (op U) (a • unitSection k U) =
      (ι i).app U a • (show Sec (tilde M₀) (chart (Base k) i ⁻¹ᵁ U) from
        (pr r i).val.app (op U) (unitSection k U)) :=
    ((pr r i).val.app (op U)).hom.map_smul a _
  rw [unit_read] at h
  unfold coefficient
  change extract _ ((pr s i).val.app (op U)
    (operation r s (pieces k (0,0)) (middle k (0,0)) (covariance k Cubic.trivial) U (a • unitSection k U))) = _
  rw [operation_chart, h]
  change extract _ ((localOp (Cubic.δ k i) (potential ((0,0) : A × A) i)).app (chart (Base k) i ⁻¹ᵁ U) _) = _
  rw [show potential ((0,0) : A × A) i = 0 by cases i <;> rfl, extract_op]

theorem read_bijective (i : Side.{u}) (U : (Z).Opens) (hu : U ≤ (ι i).opensRange) :
    Function.Bijective (coefficient k i U) :=
  (extract (chart (Base k) i ⁻¹ᵁ U)).bijective.comp
    (Effective.bij (chart (Base k)) (opening R) (common R) (route R) (Cubic.square R)
      (toCommon (form (1 : Bˣ))) i U hu)

end
end GLC1.ProjectiveLine.Cotangent
