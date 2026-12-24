import GLCCurveIntegrable
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.Determinant

open GLCCurveFlat GLCCurveDescent GLCCurveConnectionGlue GLCCurveExterior
open KaehlerDifferential TensorProduct
namespace GLCCurveIntegrableTest
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)
local notation "y" => (MvPolynomial.X 1 : P)
local notation "d" => D ℚ P
local notation "W" => Ω[P⁄ℚ]

def op (ω : W) : P →+ (W ⊗[P] P) where
  toFun a := (d a + a • ω) ⊗ₜ[P] 1
  map_zero' := by simp
  map_add' a b := by rw [map_add, add_smul, add_add_add_comm, add_tmul]

theorem rule (ω : W) : Leibniz ℚ P P (op ω) := by
  intro a b
  change (d (a*b) + (a*b) • ω) ⊗ₜ[P] (1 : P) =
    a • ((d b + b • ω) ⊗ₜ[P] (1 : P)) + d a ⊗ₜ[P] b
  rw [Derivation.leibniz, mul_smul, add_right_comm, ← smul_add, add_tmul,
    ← TensorProduct.smul_tmul', TensorProduct.smul_tmul, smul_eq_mul, mul_one]

def line (ω : W) : Global ℚ P where
  M := P
  op := op ω
  rule := rule ω

theorem at_one (ω : W) :
    curvature (op ω) (rule ω) 1 = dOne ℚ P ω ⊗ₜ[P] (1 : P) := by
  have he : op ω 1 = ω ⊗ₜ[P] (1 : P) := by
    change (d 1 + (1 : P) • ω) ⊗ₜ[P] (1 : P) = _
    rw [Derivation.map_one_eq_zero, one_smul, zero_add]
  have hw : wedge P ω ω = 0 :=
    (exteriorPower.ιMulti P 2).map_eq_zero_of_eq ![ω,ω] (i := 0) (j := 1) rfl (by decide)
  change nextD (op ω) (rule ω) (op ω 1) = _
  rw [he, extend_tmul, he, left_tmul, hw, zero_tmul]
  exact sub_zero (dOne ℚ P ω ⊗ₜ[P] (1 : P))

theorem exact_flat : globalFlat ℚ P (line (d x)) := by
  change Flat (op (d x)) (rule (d x))
  intro a
  change curvature (op (d x)) (rule (d x)) a = 0
  have e : a = a • (1 : P) := by rw [smul_eq_mul, mul_one]
  rw [e, map_smul, at_one, dOne_D, zero_tmul, smul_zero]

theorem nonflat : ¬ globalFlat ℚ P (line (x • d y)) := by
  change ¬ Flat (op (x • d y)) (rule (x • d y))
  intro h
  have hz : curvature (op (x • d y)) (rule (x • d y)) 1 = 0 := h 1
  rw [at_one, dOne_smul, dOne_D, smul_zero, add_zero] at hz
  have e := congrArg (TensorProduct.rid P (⋀[P]^2 W)) hz
  rw [TensorProduct.rid_tmul, one_smul, map_zero] at e
  let vol := exteriorPower.alternatingMapLinearEquiv (mvPolynomialBasis ℚ (Fin 2)).det
  have hv : vol (wedge P (d x) (d y)) = 1 := by
    change vol (exteriorPower.ιMulti P 2 ![d x,d y]) = 1
    unfold vol
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    have b : ![d x,d y] = ⇑(mvPolynomialBasis ℚ (Fin 2)) := by
      funext i
      fin_cases i <;> simp
    rw [b, Basis.det_self]
  rw [e, map_zero] at hv
  exact zero_ne_one hv

def opens : Set P := {x, 1-x}
instance finite : Finite opens := (show Set.Finite opens by simp [opens]).to_subtype
theorem cover : Ideal.span opens = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hx : x ∈ Ideal.span opens := Ideal.subset_span (by simp [opens])
  have hc : 1 - x ∈ Ideal.span opens := Ideal.subset_span (by simp [opens])
  simpa using (Ideal.span opens).add_mem hc hx

abbrev rings (i : opens) := Localization.Away i.val

theorem distinguished :
    chartFlat ℚ rings (restrictObj rings (line (d x))) ∧
    ¬ chartFlat ℚ rings (restrictObj rings (line (x • d y))) :=
  ⟨(flat_cover rings cover _).mp exact_flat, fun h => nonflat ((flat_cover rings cover _).mpr h)⟩
end
end GLCCurveIntegrableTest
