import GLCProjectiveLineFormGluing
import GLCProjectiveLineCechSections
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.HomologicalBicomplex

/-!
# The two-chart Čech–de Rham square

Both horizontal arrows are the actual differences on sections of the
chart pushforwards. For forms use the frames dX and −dY, so the second
chart derivative has a minus sign and the transition is X⁻².
-/

open CategoryTheory Opposite AlgebraicGeometry Polynomial KaehlerDifferential
open LaurentPolynomial (T invert)
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLC1.ProjectiveLine.DeRham
noncomputable section
universe u
open TwoChart Sections Cech Forms

variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k

abbrev Pairs := Chart k Side.zero × Chart k Side.infinity

def chartCoord (i : Side.{u}) : Chart k i ≃ₗ[k] k[X] where
  __ := coordinate k i
  map_smul' a s := by
    change coordinate k i (baseScalars k a • s) = a • coordinate k i s
    rw [Polynomial.smul_eq_C_mul, ← chartScalar_base k i]
    exact Overlap.chart_smul ((chartMap k i).app ⊤ (baseScalars k a)) s

/-- Kähler differentiation in the signed coordinate on each chart. -/
def localD (i : Side.{u}) : Chart k i →ₗ[k] Chart k i :=
  let c := chartCoord k i
  c.symm.toLinearMap.comp (((frame k i).restrictScalars k).toLinearMap.comp
    ((D k k[X]).toLinearMap.comp c.toLinearMap))

theorem localD_apply (i : Side.{u}) (s : Chart k i) :
    coordinate k i (localD k i s) = frame k i (D k k[X] (coordinate k i s)) :=
  (chartCoord k i).apply_symm_apply _

def chartD : Pairs k →ₗ[k] Pairs k :=
  (localD k Side.zero).prodMap (localD k Side.infinity)

def overlapD : Intersection k →ₗ[k] Intersection k :=
  let c := overlapCoordinate k
  c.symm.toLinearMap.comp (((laurentFrame k).restrictScalars k).toLinearMap.comp
    ((D k L₀).toLinearMap.comp c.toLinearMap))

theorem overlapD_apply (s : Intersection k) :
    overlapCoordinate k (overlapD k s) = laurentFrame k (D k L₀ (overlapCoordinate k s)) :=
  (overlapCoordinate k).apply_symm_apply _

/-- On either chart, restricting a differential along the scheme projection
and reading it on the overlap agrees with differentiating the restriction. -/
theorem restrict_D (i : Side.{u}) (p : k[X]) :
    Forms.read k i (restrictForm k i (D k k[X] p)) = D k L₀ (chartRing k i p) := by
  rw [read_restrictForm, pullForm_D]

theorem restrict_coordinate_D (i : Side.{u}) (s : Chart k i) :
    chartRing k i (coordinate k i (localD k i s)) * jacobian k i =
      laurentFrame k (D k L₀ (chartRing k i (coordinate k i s))) := by
  rw [localD_apply, ← pullForm_coordinate, pullForm_D]

/-- The two differentials commute before the total-complex sign. -/
theorem square (s : Pairs k) :
    sectionDifference k (-2) (chartD k s) = overlapD k (sectionDifference k 0 s) := by
  apply (overlapCoordinate k).injective
  rw [overlapD_apply, compare_difference, compare_difference, difference_apply,
    difference_apply, LaurentPolynomial.T_zero, mul_one, map_sub, map_sub]
  have h := restrict_coordinate_D k Side.zero s.1
  rw [jacobian_zero, mul_one] at h
  have g := restrict_coordinate_D k Side.infinity s.2
  rw [jacobian_infinity] at g
  exact congrArg₂ (· - ·) h g

/-- The only nontrivial square of the two-by-two double complex. -/
theorem doubleComplex :
    CommSq (ModuleCat.ofHom (sectionDifference k 0)) (ModuleCat.ofHom (chartD k))
      (ModuleCat.ofHom (overlapD k)) (ModuleCat.ofHom (sectionDifference k (-2))) := by
  constructor
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
  exact (square k s).symm

open HomologicalComplex

private theorem step : (ComplexShape.up ℕ).Rel 0 1 := rfl

/-- Horizontal Čech arrow between the two vertical Kähler complexes. -/
def horizontal :
    double (ModuleCat.ofHom (chartD k)) step ⟶ double (ModuleCat.ofHom (overlapD k)) step :=
  let d := ModuleCat.ofHom (overlapD k)
  mkHomFromDouble step zero_ne_one
    (ModuleCat.ofHom (sectionDifference k 0) ≫ (doubleXIso₀ d step).inv)
    (ModuleCat.ofHom (sectionDifference k (-2)) ≫ (doubleXIso₁ d step zero_ne_one).inv)
    (by
      rw [double_d _ _ zero_ne_one, Category.assoc, Iso.inv_hom_id_assoc]
      exact (doubleComplex k).w_assoc _)
    (by
      intro j _
      rw [double_d_eq_zero₀ _ _ _ _ one_ne_zero, Limits.comp_zero])

/-- Čech degree first, form degree second. Each direction is concentrated
in degrees zero and one. -/
def bicomplex : HomologicalComplex₂ (ModuleCat.{u} k) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  double (horizontal k) step

abbrev Middle := Intersection k × Pairs k

def dZero : Pairs k →ₗ[k] Middle k :=
  (sectionDifference k 0).prod (chartD k)

/-- The total sign is (δω − df) on the pair (f, ω). -/
def dOne : Middle k →ₗ[k] Intersection k :=
  (sectionDifference k (-2)).comp (LinearMap.snd _ _ _) -
    (overlapD k).comp (LinearMap.fst _ _ _)

theorem dOne_apply (s : Middle k) :
    dOne k s = sectionDifference k (-2) s.2 - overlapD k s.1 := rfl

theorem dOne_dZero (s : Pairs k) : dOne k (dZero k s) = 0 :=
  sub_eq_zero.mpr (square k s)

/-- The total complex of chart functions, overlap functions plus chart
forms, and overlap forms in degrees 0, 1, 2 respectively. -/
def total : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (ModuleCat.ofHom (dZero k)) (ModuleCat.ofHom (dOne k))
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; exact dOne_dZero k s)

end
end GLC1.ProjectiveLine.DeRham
