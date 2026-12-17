import GLCProjectiveWeightCube
import GLCProjectiveWeightResidue

/-! The ordinary cube map descends to the cohomology quotient. It acts by three and commutes with coefficient change on all three terms and on classes. -/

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

def cubeTop : Top R →ₗ[R] Top R :=
  (LinearMap.range (d₁ R)).mapQ _ (cube₂ R) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨cube₁ R x, cube_d₁ R x⟩)

theorem cube_class (x : L) : cubeTop R (classOf R x) = classOf R (cube₂ R x) := rfl

theorem cube_dlog : cubeTop R (dlog R) = (3 : R) • dlog R := by
  rw [dlog, cube_class, cube_pole, map_smul]

theorem cube_all (y : Top R) : cubeTop R y = (3 : R) • y := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change cubeTop R (classOf R x) = (3 : R) • classOf R x
  rw [class_eq, map_smul, cube_dlog, smul_comm]

theorem cube_trace : residue R (cubeTop R (dlog R)) = 3 := by
  rw [cube_dlog, map_smul, residue_dlog, smul_eq_mul, mul_one]

theorem cube_C (a : R) : cube R (LaurentPolynomial.C a) = LaurentPolynomial.C a := (cube R).commutes a

variable {R} {S : Type v} [CommRing S] (φ : R →+* S)

theorem base_cube (x : L) : laurent φ (cube R x) = cube S (laurent φ x) := by
  induction x using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | C_mul_T n a =>
    rw [map_mul, cube_C, cube_T, map_mul, change_C, change_T, map_mul, change_C,
      change_T, map_mul, cube_C, cube_T]

theorem base_cube₀ (x : P) : base₀ φ (cube₀ R x) = cube₀ S (base₀ φ x) :=
  Prod.ext map_expand map_expand

theorem base_cube₂ (x : L) : base₂ φ (cube₂ R x) = cube₂ S (base₂ φ x) := by
  rw [cube₂_apply, cube₂_apply, map_smulₛₗ, map_ofNat, base_top, base_top, base_cube]

theorem base_cube₁ (x : Middle R) : base₁ φ (cube₁ R x) = cube₁ S (base₁ φ x) := by
  refine Prod.ext (base_cube φ x.1) (detect_forms S ?_)
  change forms S (base₀ φ (cubeForms R x.2)) = forms S (cubeForms S (base₀ φ x.2))
  rw [change_forms, cube_forms, base_cube₂, cube_forms, change_forms]

theorem base_cubeTop (x : Top R) :
    changeTop φ (cubeTop R x) = cubeTop S (changeTop φ x) := by
  rw [cube_all, cube_all, map_smulₛₗ, map_ofNat]

end
end GLC1.ProjectiveLine.Weight
