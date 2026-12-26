import GLCAmitsurLoopDerived
import GLCAmitsurShiftTest

/-! Integral Gaussian cover and multiplication by two. The test uses
one actual based 1-simplex, detected by its shifted derived fraction. -/
open CategoryTheory Simplicial DerivedCategory
open GLCAmitsurRoofTest GLCAmitsurShift GLCAmitsurShiftTest GLCAmitsurLoop
attribute [local instance] HasDerivedCategory.standard line_projective twice_mono
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace GLCAmitsurLoopTest

abbrev M := simplicialWord twice R B

theorem kanSpace : SSet.KanComplex (space M) := kan M

def edge : basedEdges M := (edgeClass_surjective M generator).choose

theorem endpoints : d M 1 edge.val = 0 ∧ d M 0 edge.val = 0 :=
  ⟨edge.property.2, edge.property.1⟩

theorem represents : edgeClass M edge = generator :=
  (edgeClass_surjective M generator).choose_spec

def gaussian : CategoryTheory.Aut (base M) := turn M edge

theorem computes_fraction :
    (piDerived twice R coeff coeff_one belowR gaussian).toAdd = fraction := by
  rw [gaussian, piDerived_turn, represents, computes]

theorem live : gaussian ≠ 1 := by
  intro h
  have e := computes_fraction
  rw [h, map_one] at e
  exact order_two.1 e.symm

theorem square_one : gaussian * gaussian = 1 := by
  apply (piDerived twice R coeff coeff_one belowR).injective
  rw [map_mul, map_one]
  apply Multiplicative.toAdd.injective
  change (piDerived twice R coeff coeff_one belowR gaussian).toAdd +
    (piDerived twice R coeff coeff_one belowR gaussian).toAdd = 0
  rw [computes_fraction]
  exact order_two.2

theorem based_zero : turn M 0 = 1 := CategoryTheory.Aut.ext (loop_zero M)

theorem doubled_fills :
    ∃ t : M _⦋2⦌, D M 2 t = edge.val ∧ D M 0 t = edge.val ∧ D M 1 t = 0 :=
  (triangle_iff M edge edge 0).mpr (square_one.trans based_zero.symm)

theorem single_does_not_fill :
    ¬ ∃ t : M _⦋2⦌, D M 2 t = 0 ∧ D M 0 t = edge.val ∧ D M 1 t = 0 := by
  intro h
  have z := (triangle_iff M 0 edge 0).mp h
  rw [based_zero, one_mul] at z
  exact live z

end GLCAmitsurLoopTest
