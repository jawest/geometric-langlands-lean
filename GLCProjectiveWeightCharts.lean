import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-! Two polynomial charts, with Y = X⁻¹. Regular forms have disjoint weights in the dlog X frame because dX = X dlog X and −dY = Y dlog X. -/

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

abbrev Middle := L × P

def anchor : P →ₗ[R] R := (lcoeff R 0).comp (LinearMap.fst _ _ _)

def res : L →ₗ[R] R where
  toFun p := p 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pole : R →ₗ[R] L := LinearMap.toSpanSingleton R _ 1

theorem pole_apply (c : R) : pole R c = LaurentPolynomial.C c := by
  change c • (1 : L) = _
  rw [LaurentPolynomial.smul_eq_C_mul, mul_one]

theorem res_pole (c : R) : res R (pole R c) = c := by
  rw [pole_apply]
  exact Finsupp.single_eq_same

def diagonal : R →ₗ[R] P := (Algebra.linearMap R R[X]).prod (Algebra.linearMap R R[X])

theorem diagonal_apply (c : R) : diagonal R c = (C c, C c) := rfl

theorem anchor_diagonal (c : R) : anchor R (diagonal R c) = c := coeff_C_zero

/-- Infinity minus zero. The two regular form frames are dX and −dY. -/
def delta : P →ₗ[R] L :=
  (invert.toLinearMap.comp (toLaurentAlg.toLinearMap.comp (LinearMap.snd _ _ _))) -
    toLaurentAlg.toLinearMap.comp (LinearMap.fst _ _ _)

def shift : P →ₗ[R] P := (LinearMap.mulRight R X).prodMap (LinearMap.mulRight R X)
def forms : P →ₗ[R] L := (delta R).comp (shift R)
def grad : P →ₗ[R] P := (derivative (R := R)).prodMap (-(derivative (R := R)))

theorem delta_apply (x : P) :
    delta R x = invert x.2.toLaurent - x.1.toLaurent := rfl

theorem forms_apply (x : P) :
    forms R x = invert (x.2 * X).toLaurent - (x.1 * X).toLaurent := rfl

theorem grad_apply (x : P) : grad R x = (derivative x.1, -derivative x.2) := rfl

theorem nat_coeff (p : R[X]) (i : ℕ) : p.toLaurent i = p.coeff i := by
  rw [toLaurent_apply, Finsupp.mapDomain_apply Nat.cast_injective, toFinsupp_apply]

theorem neg_coeff (p : R[X]) {i : ℤ} (h : i < 0) : p.toLaurent i = 0 := by
  rw [toLaurent_apply]
  apply Finsupp.mapDomain_notin_range
  rintro ⟨j,hj⟩
  omega

theorem delta_zero (x : P) : delta R x 0 = x.2.coeff 0 - x.1.coeff 0 := by
  rw [delta_apply, Finsupp.sub_apply, LaurentPolynomial.invert_apply, neg_zero]
  exact congrArg₂ (· - ·) (nat_coeff R _ 0) (nat_coeff R _ 0)

theorem delta_pos (x : P) (i : ℕ) :
    delta R x (↑(i+1 : ℕ)) = -x.1.coeff (i+1) := by
  rw [delta_apply, Finsupp.sub_apply, LaurentPolynomial.invert_apply, neg_coeff R _ (by omega),
    zero_sub, nat_coeff]

theorem delta_neg (x : P) (i : ℕ) :
    delta R x (-↑(i+1 : ℕ)) = x.2.coeff (i+1) := by
  rw [delta_apply, Finsupp.sub_apply, LaurentPolynomial.invert_apply, neg_neg,
    nat_coeff, neg_coeff R _ (by omega), sub_zero]

theorem forms_zero (x : P) : forms R x 0 = 0 := by
  rw [show forms R x = delta R (x.1 * X, x.2 * X) from rfl, delta_zero]
  simp

theorem forms_pos (x : P) (i : ℕ) : forms R x (↑(i+1 : ℕ)) = -x.1.coeff i := by
  rw [show forms R x = delta R (x.1 * X, x.2 * X) from rfl, delta_pos, coeff_mul_X]

theorem forms_neg (x : P) (i : ℕ) : forms R x (-↑(i+1 : ℕ)) = x.2.coeff i := by
  rw [show forms R x = delta R (x.1 * X, x.2 * X) from rfl, delta_neg, coeff_mul_X]

end
end GLC1.ProjectiveLine.Weight
