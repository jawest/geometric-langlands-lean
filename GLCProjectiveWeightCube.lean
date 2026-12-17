import GLCProjectiveWeightNatural
import Mathlib.Algebra.Polynomial.Expand

/-! Ordinary pullback under X ↦ X³. Polynomial forms acquire the Jacobian 3X² on each chart, and the logarithmic form on the overlap acquires the factor 3. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial
open LaurentPolynomial (T invert)
variable (R : Type u) [CommRing R]
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

def cube : L →ₐ[R] L := AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.mulLeft (3 : ℤ))

theorem cube_T (n : ℤ) : cube R (T n) = T (3*n) := Finsupp.mapDomain_single

theorem cube_chart (p : R[X]) : cube R p.toLaurent = (expand R 3 p).toLaurent := by
  have h : (cube R).comp toLaurentAlg = toLaurentAlg.comp (expand R 3) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, toLaurentAlg_apply, toLaurent_X, cube_T, expand_X,
      toLaurent_X_pow, mul_one, Nat.cast_ofNat]
  exact DFunLike.congr_fun h p

theorem cube_invert (f : L) : cube R (invert f) = invert (cube R f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, map_smul, map_smul,
      LaurentPolynomial.invert_T, cube_T, cube_T, LaurentPolynomial.invert_T, mul_neg]

def cube₂ : L →ₗ[R] L := (3 : R) • (cube R).toLinearMap

theorem cube₂_apply (x : L) : cube₂ R x = (3 : R) • cube R x := rfl

theorem cube_euler (f : L) : euler R (cube R f) = cube₂ R (euler R f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, map_smul, map_smul,
      cube_T, euler_T, euler_T, cube₂_apply, map_smul, cube_T, Int.cast_mul,
      Int.cast_ofNat, mul_smul]

def cube₀ : P →ₗ[R] P := (expand R 3).toLinearMap.prodMap (expand R 3).toLinearMap

def cubeForm : R[X] →ₗ[R] R[X] :=
  (3 : R) • ((LinearMap.mulRight R (X ^ 2 : R[X])).comp (expand R 3).toLinearMap)

def cubeForms : P →ₗ[R] P := (cubeForm R).prodMap (cubeForm R)
def cube₁ : Middle R →ₗ[R] Middle R := (cube R).toLinearMap.prodMap (cubeForms R)

theorem cube_delta (p : P) : delta R (cube₀ R p) = cube R (delta R p) := by
  change delta R (expand R 3 p.1, expand R 3 p.2) = _
  rw [delta_apply, delta_apply, map_sub, cube_invert, cube_chart, cube_chart]

theorem cubeForm_X (p : R[X]) : cubeForm R p * X = (3 : R) • expand R 3 (p * X) := by
  change ((3 : R) • (expand R 3 p * X^2)) * X = _
  rw [smul_mul_assoc, mul_assoc, ← pow_succ, map_mul, expand_X]

theorem cube_forms (x : P) : forms R (cubeForms R x) = cube₂ R (forms R x) := by
  have e : shift R (cubeForms R x) = (3 : R) • cube₀ R (shift R x) :=
    Prod.ext (cubeForm_X R x.1) (cubeForm_X R x.2)
  rw [forms, LinearMap.comp_apply, e, map_smul, cube_delta]
  rfl

theorem cube_grad (x : P) : grad R (cube₀ R x) = cubeForms R (grad R x) := by
  apply detect_forms R
  rw [square, cube_delta, cube_euler, cube_forms, square]

theorem cube_d₀ (x : P) : d₀ R (cube₀ R x) = cube₁ R (d₀ R x) :=
  Prod.ext (cube_delta R x) (cube_grad R x)

theorem cube_d₁ (x : Middle R) : d₁ R (cube₁ R x) = cube₂ R (d₁ R x) := by
  change forms R (cubeForms R x.2) - euler R (cube R x.1) = _
  rw [cube_forms, cube_euler, d₁_apply, map_sub]

theorem cube_pole (a : R) : cube₂ R (pole R a) = (3 : R) • pole R a := by
  change (3 : R) • cube R (a • (1 : L)) = (3 : R) • (a • (1 : L))
  rw [map_smul, map_one]

end
end GLC1.ProjectiveLine.Weight
