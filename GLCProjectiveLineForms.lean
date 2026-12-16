import GLCProjectiveLineGluing
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Kähler pullback on the two-chart Laurent overlap

The overlap coordinate ring is k[X,X⁻¹]. Compute the pullbacks of the
two polynomial differential modules using the actual chart algebra maps.
-/

open Polynomial KaehlerDifferential
open LaurentPolynomial (T invert)
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLC1.ProjectiveLine.Forms
noncomputable section
universe u
open TwoChart

variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k

section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Pullback of differentials along a specified k-algebra map. -/
def pullForm (f : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄k] :=
  letI := f.toRingHom.toAlgebra
  (KaehlerDifferential.map k k A B).restrictScalars k

theorem pullForm_D (f : A →ₐ[k] B) (a : A) :
    pullForm k f (D k A a) = D k B (f a) := by
  letI := f.toRingHom.toAlgebra
  exact KaehlerDifferential.map_D k k A B a

theorem pullForm_smul (f : A →ₐ[k] B) (a : A) (ω : Ω[A⁄k]) :
    pullForm k f (a • ω) = f a • pullForm k f ω := by
  letI := f.toRingHom.toAlgebra
  change KaehlerDifferential.map k k A B (a • ω) = algebraMap A B a • _
  rw [map_smul, IsScalarTower.algebraMap_smul]
  rfl

end

/-- The inverse Leibniz rule in Ω[k[X,X⁻¹]/k]. -/
theorem D_inverse : D k L₀ (T (-1)) = -(T (-2) : L₀) • D k L₀ (T 1) := by
  have h : (T (-1) : L₀) * T 1 = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  have e := (D k L₀).leibniz_of_mul_eq_one h
  rw [pow_two, ← LaurentPolynomial.T_add] at e
  exact e

theorem invert_dX :
    pullForm k invert.toAlgHom (D k L₀ (T 1)) = -(T (-2) : L₀) • D k L₀ (T 1) := by
  rw [pullForm_D]
  change D k L₀ (invert (T 1)) = _
  rw [LaurentPolynomial.invert_T, D_inverse]

theorem invert_dlog :
    pullForm k invert.toAlgHom ((T (-1) : L₀) • D k L₀ (T 1)) =
      -((T (-1) : L₀) • D k L₀ (T 1)) := by
  rw [pullForm_smul, invert_dX, smul_smul, mul_neg, neg_smul]
  change -((invert (T (-1) : L₀) * T (-2)) • D k L₀ (T 1)) = _
  rw [LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add]
  rfl

private theorem tower : IsScalarTower k k[X] L₀ :=
  IsScalarTower.of_algebraMap_eq fun a => (toLaurentAlg.commutes a).symm

attribute [local instance] tower

private theorem etale : Algebra.FormallyEtale k[X] L₀ :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (X : k[X]))

attribute [local instance] etale

/-- Localization of the free polynomial differential module gives the dX frame. -/
def laurentFrame : Ω[L₀⁄k] ≃ₗ[L₀] L₀ :=
  (tensorKaehlerEquivOfFormallyEtale k k[X] L₀).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L₀ L₀) (polynomialEquiv k)).trans
      (TensorProduct.AlgebraTensorModule.rid k[X] L₀ L₀))

theorem laurentFrame_dX : laurentFrame k (D k L₀ (T 1)) = 1 := by
  rw [← toLaurent_X, ← LaurentPolynomial.algebraMap_eq_toLaurent, laurentFrame,
    LinearEquiv.trans_apply, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    TensorProduct.AlgebraTensorModule.rid_tmul, polynomialEquiv_D, derivative_X, one_smul]
  rfl

/-- Restrict the first chart directly and the second by inversion. -/
def chartRing : Side.{u} → k[X] →ₐ[k] L₀
  | Side.zero => toLaurentAlg
  | Side.infinity => invert.toAlgHom.comp toLaurentAlg

/-- The coordinates are taken in the frames dX and −dY respectively. -/
def frame : Side.{u} → (Ω[k[X]⁄k] ≃ₗ[k[X]] k[X])
  | Side.zero => polynomialEquiv k
  | Side.infinity => (polynomialEquiv k).trans (LinearEquiv.neg k[X])

def jacobian (i : Side.{u}) : L₀ :=
  laurentFrame k (pullForm k (chartRing k i) ((frame k i).symm 1))

theorem jacobian_zero : jacobian k Side.zero = 1 := by
  change laurentFrame k (pullForm k toLaurentAlg ((polynomialEquiv k).symm 1)) = 1
  rw [polynomialEquiv_symm, one_smul, pullForm_D, toLaurentAlg_apply, toLaurent_X, laurentFrame_dX]

theorem jacobian_infinity : jacobian k Side.infinity = T (-2) := by
  change laurentFrame k (pullForm k (chartRing k Side.infinity)
    ((polynomialEquiv k).symm (-1))) = _
  rw [polynomialEquiv_symm, neg_smul, one_smul, map_neg, pullForm_D]
  change laurentFrame k (-(D k L₀ (invert (toLaurent (X : k[X]))))) = _
  rw [toLaurent_X, LaurentPolynomial.invert_T, D_inverse, map_neg, map_smul,
    laurentFrame_dX, smul_eq_mul, mul_one, neg_neg]

theorem pullForm_coordinate (i : Side.{u}) (ω : Ω[k[X]⁄k]) :
    laurentFrame k (pullForm k (chartRing k i) ω) =
      chartRing k i (frame k i ω) * jacobian k i := by
  have h : (frame k i ω) • ((frame k i).symm 1) = ω := by
    apply (frame k i).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [← h]
  rw [pullForm_smul, map_smul, smul_eq_mul, jacobian]

end
end GLC1.ProjectiveLine.Forms
