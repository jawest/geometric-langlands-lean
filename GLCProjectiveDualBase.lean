import GLCProjectiveEffectiveLocal

/-! The scalar extension k[ε] → R[ε] acts on both coefficients. Regard ELine's coordinate operator as a derivation over the full dual-number base. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.DualForms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Effective KaehlerDifferential
open LaurentPolynomial (T)
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
local notation "K" => DualNumber k
local notation "A" => DualNumber R

scoped instance (priority := low) dualAlgebra : Algebra K A :=
  (dual (algebraMap k R)).toAlgebra

scoped instance (priority := low) dualTower : IsScalarTower k K A :=
  IsScalarTower.of_algebraMap_eq (R := k) (S := K) («A» := A) (fun _ =>
    TrivSqZeroExt.ext rfl (map_zero (algebraMap k R)).symm)

scoped instance (priority := low) dualSelf : SMulCommClass K K A where
  smul_comm c y z := by
    simp only [Algebra.smul_def]
    exact mul_left_comm _ _ _

scoped instance (priority := low) dualComm : SMulCommClass K R A where
  smul_comm c y z := by
    simp only [Algebra.smul_def]
    exact mul_left_comm _ _ _

theorem eps (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    algebraMap (DualNumber k) (DualNumber R) (tiny 1) = tiny 1 :=
  TrivSqZeroExt.ext (map_zero (algebraMap k R)) (map_one (algebraMap k R))

theorem D_eps (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    D (DualNumber k) (DualNumber R) (tiny 1) = 0 := by
  rw [← eps k R, Derivation.map_algebraMap]

def baseDer (d : Derivation k R R) : Derivation K A A where
  toFun := relative d
  map_add' := map_add (relative d)
  map_smul' c x := by
    change relative d (c • x) = c • relative d x
    rw [Algebra.smul_def, Derivation.leibniz, Algebra.smul_def c]
    change _ + x • relative d (dual (algebraMap k R) c) = _
    rw [relative_constant, smul_zero, add_zero]
    rfl
  map_one_eq_zero' := Derivation.map_one_eq_zero (relative d)
  leibniz' := Derivation.leibniz (relative d)

theorem expand (z : A) :
    algebraMap R A z.fst + tiny 1 * algebraMap R A z.snd = z := by
  refine TrivSqZeroExt.ext ?_ ?_
  · change z.fst + 0 * z.snd = z.fst
    rw [zero_mul, add_zero]
  · change 0 + (0 * 0 + 1 * z.snd) = z.snd
    rw [zero_add, zero_mul, zero_add, one_mul]

def includeForm : Ω[R⁄k] →ₗ[R] Ω[A⁄K] :=
  KaehlerDifferential.map k K R A

theorem include_D (a : R) :
    includeForm (D k R a) = D K A (algebraMap R A a) :=
  KaehlerDifferential.map_D k K R A a

end
end GLC1.ProjectiveLine.DualForms
