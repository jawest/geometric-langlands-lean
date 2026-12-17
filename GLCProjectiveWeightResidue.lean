import GLCProjectiveWeightNatural
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The actual top cohomology quotient of the signed complex. Its distinguished element is the class of the constant Laurent coefficient in the dlog X frame. -/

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

abbrev Top := L ⧸ LinearMap.range (d₁ R)

def trace : Top R →ₗ[R] R :=
  (LinearMap.range (d₁ R)).liftQ (res R) (by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (trace_boundary R x))

def classOf : L →ₗ[R] Top R := (LinearMap.range (d₁ R)).mkQ

theorem trace_class (x : L) : trace R (classOf R x) = res R x := rfl

theorem class_boundary (x : Middle R) : classOf R (d₁ R x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)

def residue : Top R ≃ₗ[R] R where
  __ := trace R
  invFun c := classOf R (pole R c)
  left_inv y := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have e := congrArg (classOf R) (level₂ R x)
    rw [map_add, class_boundary, zero_add] at e
    exact e.symm
  right_inv := res_pole R

def dlog : Top R := classOf R (pole R 1)

theorem residue_dlog : residue R (dlog R) = 1 := res_pole R 1

theorem dlog_ne [Nontrivial R] : dlog R ≠ 0 := by
  intro h
  have e := residue_dlog R
  rw [h, map_zero] at e
  exact zero_ne_one e

theorem class_eq (x : L) : classOf R x = res R x • dlog R := by
  apply (residue R).injective
  rw [map_smul, residue_dlog, smul_eq_mul, mul_one]
  rfl

variable {R} {S : Type v} [CommRing S] (φ : R →+* S)

def changeTop : Top R →ₛₗ[φ] Top S :=
  (LinearMap.range (d₁ R)).mapQ _ (base₂ φ) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨base₁ φ x, change_d₁ φ x⟩)

theorem change_class (x : L) : changeTop φ (classOf R x) = classOf S (base₂ φ x) := rfl

theorem change_trace (y : Top R) : residue S (changeTop φ y) = φ (residue R y) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact change_res φ x

theorem change_dlog : changeTop φ (dlog R) = dlog S := by
  apply (residue S).injective
  rw [change_trace, residue_dlog, residue_dlog, map_one]

end
end GLC1.ProjectiveLine.Weight
