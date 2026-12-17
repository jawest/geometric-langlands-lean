import GLCProjectiveWeightProduct
import Mathlib.Algebra.TrivSqZeroExt

/-! The inclusion of constants and logarithmic residues is multiplicative. The opposite map fails on cochains, as X on the zero chart times X⁻¹ dlog X contributes residue one. -/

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

local notation "H" => TrivSqZeroExt R R

def includeModes : H →ₗ[R] Total R where
  toFun x := (diagonal R x.fst,0,pole R x.snd)
  map_add' x y := Prod.ext (map_add (diagonal R) x.fst y.fst)
    (Prod.ext (zero_add _).symm (map_add (pole R) x.snd y.snd))
  map_smul' a x := Prod.ext (map_smul (diagonal R) a x.fst)
    (Prod.ext (smul_zero _).symm (map_smul (pole R) a x.snd))

def project : Total R →ₗ[R] H where
  toFun x := (anchor R x.1, res R x.2.2)
  map_add' _ _ := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := TrivSqZeroExt.ext (map_smul _ _ _) (map_smul _ _ _)

theorem project_include (a : H) : project R (includeModes R a) = a :=
  TrivSqZeroExt.ext (anchor_diagonal R a.fst) (res_pole R a.snd)

theorem project_d (x : Total R) : project R (differential R x) = 0 :=
  TrivSqZeroExt.ext (map_zero (anchor R)) (trace_boundary R _)

theorem d_include (a : H) : differential R (includeModes R a) = 0 :=
  Prod.ext rfl (Prod.ext (diagonal_closed R a.fst) (map_zero (d₁ R)))

def lower (x : Total R) : Total R := (h₁ R x.2.1,h₂ R x.2.2,0)

theorem retract (x : Total R) :
    x = lower R (differential R x) + differential R (lower R x) + includeModes R (project R x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x.1 = h₁ R (d₀ R x.1) + 0 + diagonal R (anchor R x.1)
    rw [add_zero, ← level₀]
  · change x.2.1 = h₂ R (d₁ R x.2.1) + d₀ R (h₁ R x.2.1) + 0
    rw [add_zero, ← level₁]
  · change x.2.2 = 0 + d₁ R (h₂ R x.2.2) + pole R (res R x.2.2)
    rw [zero_add, ← level₂]

theorem include_read (a : H) : includeModes R a =
    (algebraMap R P a.fst, (0,0), algebraMap R L a.snd) :=
  Prod.ext rfl (Prod.ext rfl (pole_apply R a.snd))

theorem include_mul (a b : H) :
    includeModes R (a*b) = multiply R (includeModes R a) (includeModes R b) := by
  have e : (a*b).snd = a.fst*b.snd+a.snd*b.fst := rfl
  simp only [include_read, multiply, TrivSqZeroExt.fst_mul, e, map_mul, map_add,
    AlgHom.commutes, map_zero, zero_mul, mul_zero, zero_add, add_zero, sub_zero]

theorem unit (x : Total R) :
    multiply R (includeModes R 1) x = x ∧ multiply R x (includeModes R 1) = x := by
  simp only [include_read, multiply, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one,
    map_one, map_zero, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero,
    Prod.mk.eta, and_self]

def chartX : Total R := ((X,0),0,0)
def inverseForm : Total R := (0,0,T (-1))

theorem cross : multiply R (chartX R) (inverseForm R) = (0,0,1) := by
  have h : left R (X,0) = T 1 := toLaurent_X
  simp only [chartX, inverseForm, multiply, h, Prod.fst_zero, Prod.snd_zero, mul_zero,
    zero_mul, map_zero, add_zero, sub_zero, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero]
  rfl

theorem projection_test [Nontrivial R] :
    project R (multiply R (chartX R) (inverseForm R)) ≠
      project R (chartX R) * project R (inverseForm R) := by
  have h : project R (chartX R) = 0 := TrivSqZeroExt.ext coeff_X_zero (map_zero (res R))
  rw [cross, h, zero_mul]
  intro e
  have a : res R 1 = 1 := Finsupp.single_eq_same
  exact one_ne_zero (a.symm.trans (congrArg TrivSqZeroExt.snd e))

end
end GLC1.ProjectiveLine.Weight
