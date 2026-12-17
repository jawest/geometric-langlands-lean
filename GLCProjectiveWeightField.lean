import GLCProjectiveWeightContract
import GLCProjectiveCupFrames
import GLCProjectiveCartierSections

/-! Termwise linear equivalences on the original field section modules. Reversing the Čech sign also reverses the comparison of oriented residue generators. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial
open LaurentPolynomial (T invert)
variable (R : Type u) [Field R]
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

open TwoChart Sections Cech
local notation "δ₀" => sectionDifference R 0
local notation "δ₁" => sectionDifference R (-2)

/-- The earlier model takes zero minus infinity. Negate precisely the terms of Čech degree one. -/
def chart : DeRham.Pairs R ≃ₗ[R] P := Cup.charts R

def edge : Intersection R ≃ₗ[R] L :=
  (overlapCoordinate R).trans (LinearEquiv.neg R : L ≃ₗ[R] L)

def edgeForm : Intersection R ≃ₗ[R] L :=
  (Cartier.readLog R).trans (LinearEquiv.neg R : L ≃ₗ[R] L)

def mid : DeRham.Middle R ≃ₗ[R] Middle R := (edge R).prodCongr (chart R)

theorem field_delta (x : DeRham.Pairs R) :
    delta R (chart R x) = edge R (δ₀ x) := by
  change _ = -overlapCoordinate R (δ₀ x)
  rw [Cartier.section_functions, neg_sub]
  rfl

theorem field_forms (x : DeRham.Pairs R) :
    forms R (chart R x) = edgeForm R (δ₁ x) := by
  change _ = -Cartier.readLog R (δ₁ x)
  rw [Cartier.section_forms, neg_sub]
  rfl

theorem field_euler (f : L) : euler R f = Cartier.euler R f := by
  apply LaurentPolynomial.ext
  intro i
  rw [euler_coeff, Cartier.euler_coeff, mul_comm]

theorem field_overlap (x : Intersection R) :
    euler R (edge R x) = edgeForm R (DeRham.overlapD R x) := by
  change euler R (-overlapCoordinate R x) = -Cartier.readLog R (DeRham.overlapD R x)
  rw [map_neg, field_euler]
  exact congrArg Neg.neg (congrArg (Cartier.logFrame R) (DeRham.overlapD_apply R x)).symm

theorem field_grad (x : DeRham.Pairs R) :
    grad R (chart R x) = chart R (DeRham.chartD R x) := by
  apply detect_forms R
  rw [square, field_delta, field_overlap, field_forms, DeRham.square]

theorem field_d₀ (x : DeRham.Pairs R) :
    d₀ R (chart R x) = mid R (DeRham.dZero R x) :=
  Prod.ext (field_delta R x) (field_grad R x)

theorem field_d₁ (x : DeRham.Middle R) :
    d₁ R (mid R x) = edgeForm R (DeRham.dOne R x) := by
  change forms R (chart R x.2) - euler R (edge R x.1) = _
  rw [field_forms, field_overlap, DeRham.dOne_apply, map_sub]

theorem field_anchor (x : DeRham.Pairs R) : anchor R (chart R x) = Rigid.atZero R x := rfl

theorem field_pole (c : R) : edgeForm R (Rigid.pole R c) = pole R (-c) := by
  rw [Rigid.pole_apply, map_smul, map_neg]
  have e : edgeForm R (DeRham.dlog R) = -1 := by
    change -(overlapCoordinate R ((overlapCoordinate R).symm (T (-1))) * T 1) = _
    rw [LinearEquiv.apply_symm_apply, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero]
  rw [e, smul_neg]
  rfl

theorem field_trace (x : Intersection R) :
    res R (edgeForm R x) = -DeRham.residue R x := by
  have h := congrArg (fun z => res R (edgeForm R z)) (Rigid.level_two R x)
  dsimp only at h
  rw [map_add, ← field_d₁, field_pole, map_add, trace_boundary, res_pole, zero_add] at h
  exact h

theorem field_h₁ (x : DeRham.Middle R) :
    h₁ R (mid R x) = chart R (Rigid.hOne R x) := by
  apply detect R
  · rw [field_delta, h₁_apply, (split₀ R _).1]
    exact congrArg (edge R) (Rigid.lift_function R x.1).symm
  · rw [h₁_apply, (split₀ R _).2, field_anchor]
    exact (Rigid.lift_based R x.1).symm

theorem field_h₂ (x : Intersection R) :
    h₂ R (edgeForm R x) = mid R (Rigid.hTwo R x) := by
  refine Prod.ext (map_zero (edge R)).symm (detect_forms R ?_)
  change forms R (lift₁ R (edgeForm R x)) = forms R (chart R (Rigid.liftForm R x))
  rw [split₁, field_trace, field_forms, Rigid.lift_form, map_sub, field_pole]

end
end GLC1.ProjectiveLine.Weight
