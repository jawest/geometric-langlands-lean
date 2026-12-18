import GLCProjectiveCotangentRead
import GLCProjectiveCotangentFactor

/-! The signed forms sheaf itself represents relative derivations. The target is any module sheaf on the cubic model, with no chosen chart presentations. -/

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
local notation "Z" => space (Base k)
local notation "F₀" => glued (form (1 : Bˣ))

open KaehlerDifferential
open KUniversal (scalar_num extract)

def frame : Side.{u} → (Ω[A⁄R] ≃ₗ[A] A)
  | .zero => polynomialEquiv R
  | .infinity => (polynomialEquiv R).trans (LinearEquiv.neg A)

theorem chart_D (i : Side.{u}) (a : A) : frame k i (D R A a) = Cubic.δ k i a := by
  cases i
  · exact polynomialEquiv_D _ _
  · exact congrArg Neg.neg (polynomialEquiv_D _ _)

theorem diff_num (i : Side.{u}) (U : (Z).Opens) (hu : U ≤ (chart (Base k) i).opensRange)
    (a : A) : coefficient k i U (differentiate k U (param i U hu a)) =
      poly k (chart (Base k) i ⁻¹ᵁ U) (frame k i (D R A a)) := by
  rw [read_d, param_read, chart_D]
  exact scalar_num _ _ _

def signedD : Relative k F₀ where
  app := differentiate k
  res := diff_res k
  mul U a b := by
    have h (i : Side.{u}) : coefficient k i U (differentiate k U (a*b)) =
        coefficient k i U (b • differentiate k U a + a • differentiate k U b) := by
      rw [read_add, read_smul, read_smul, read_d, read_d, read_d, map_mul, KUniversal.scalar_mul]
    apply Effective.unique (boundary (form (1 : Bˣ))) U
    intro i
    exact (extract (chart (Base k) i ⁻¹ᵁ U)).injective (h i)
  constant i U hu c := by
    apply (read_bijective k i U hu).1
    rw [diff_num, Derivation.map_algebraMap, map_zero, map_zero]
    unfold coefficient
    rw [map_zero, map_zero]

theorem frame_unit (i : Side.{u}) :
    IsUnit (frame k i (D R A X)) := by
  rw [chart_D]
  cases i
  · exact (show IsUnit (derivative (X : A)) by rw [derivative_X]; exact isUnit_one)
  · exact (show IsUnit (-derivative (X : A)) by rw [derivative_X]; exact isUnit_one.neg)

theorem signed_free : Free (signedD k) := by
  intro i U hu
  let t := param i U hu X
  let u := poly k (chart (Base k) i ⁻¹ᵁ U) (frame k i (D R A X))
  have e (z : Γ(Z,U)) : coefficient k i U (z • (signedD k).app U t) = ringChart i U hu z * u := by
    change coefficient k i U (z • differentiate k U (param i U hu X)) = _
    rw [read_smul, diff_num]
    rfl
  have b : IsUnit u := (frame_unit k i).map _
  constructor
  · intro a c h
    apply (ringChart i U hu).injective
    apply b.mul_left_inj.mp
    rw [← e, ← e]
    exact congrArg (coefficient k i U) h
  · intro x
    refine ⟨(ringChart i U hu).symm (coefficient k i U x * (b.unit⁻¹).val), ?_⟩
    apply (read_bijective k i U hu).1
    rw [e, RingEquiv.apply_symm_apply, mul_assoc, show (b.unit⁻¹).val * u = 1 from b.unit.inv_mul, mul_one]

theorem universal {N : (space (Base k)).Modules} (d : Relative k N) :
    ∃! f : F₀ ⟶ N, ∀ U a, f.val.app (op U) ((signedD k).app U a) = d.app U a :=
  glue_unique (signedD k) d (signed_free k)

end
end GLC1.ProjectiveLine.Cotangent
