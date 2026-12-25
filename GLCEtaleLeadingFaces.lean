import GLCEtalePolynomialFaces
import GLCJetHomogeneousActualEndpoint
import GLCJetHomogeneousAdditivity
import Mathlib.Tactic.Ring

open Algebra TensorProduct MvPolynomial
namespace GLCJet.EtalePolynomialFaces
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 3000000
set_option maxRecDepth 2400

open SecondDiagonal
variable (k : Type u) [CommRing k] (σ : Type u)
variable (B : Type u) [CommRing B] [Algebra k B] [Algebra (P k σ) B]
variable [IsScalarTower k (P k σ) B] [Algebra.FormallyEtale (P k σ) B]

abbrev Step (i : σ) : Three k B :=
  point2 k B (algebraMap (P k σ) B (X i)) -
    point1 k B (algebraMap (P k σ) B (X i))

def evaluateShort (n : ℕ) (f : B →+* Three k B) :
    MvPolynomial σ B →+*
      (MvPolynomial (σ ⊕ σ) B ⧸ MixedTripleCoordinates.variablesIdeal σ B^(n+1)) :=
  (MixedTripleCoordinates.etaleTripleCoordinateEquiv k σ B n).toRingHom.comp
    ((Ideal.Quotient.mk _).comp (eval₂Hom f (Step k σ B)))

theorem evaluateShort_C (n : ℕ) (f : B →+* Three k B) (b : B) :
    evaluateShort k σ B n f (C b) =
      MixedTripleCoordinates.etaleTripleCoordinateEquiv k σ B n (Ideal.Quotient.mk _ (f b)) := by
  unfold evaluateShort
  rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_C]
  rfl

theorem evaluateShort_X (n : ℕ) (f : B →+* Three k B) (i : σ) :
    evaluateShort k σ B n f (X i) = Ideal.Quotient.mk _ (X (Sum.inr i)) := by
  unfold evaluateShort
  rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_X']
  exact MixedTripleCoordinates.etaleTripleCoordinate_step12 k σ B n i

theorem actualShort_eval (n : ℕ) :
    (edgeCoordinate k σ B n 1 2).comp (Ideal.Quotient.mk _) =
      evaluateShort k σ B n (point1 k B).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro b
    rw [RingHom.comp_apply, constant_on_edge, evaluateShort_C]
    rfl
  · intro i
    rw [RingHom.comp_apply, step_on_12, evaluateShort_X]

theorem frozenShort_eval (n : ℕ) :
    (Ideal.Quotient.mk _).comp (CoefficientJet.shortStepRight (R := B) (σ := σ)).toRingHom =
      evaluateShort k σ B n (point0 k B).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro b
    rw [RingHom.comp_apply, evaluateShort_C]
    change Ideal.Quotient.mk _ (CoefficientJet.shortStepRight (C b)) =
      MixedTripleCoordinates.etaleTripleCoordinateEquiv k σ B n (Ideal.Quotient.mk _ (point0 k B b))
    rw [CoefficientJet.shortStepRight, MvPolynomial.aeval_C, zero_endpoint_triple_coordinate]
    rfl
  · intro i
    rw [RingHom.comp_apply, evaluateShort_X]
    change Ideal.Quotient.mk _ (CoefficientJet.shortStepRight (X i)) = _
    rw [CoefficientJet.shortStepRight, MvPolynomial.aeval_X]

/-- Freezing middle coefficients is valid on the top homogeneous layer,
not on an arbitrary polynomial at a fixed order. -/
theorem actualShort_equals_frozen_on_top (n : ℕ) (p : MvPolynomial σ B) (hp : p.IsHomogeneous n) :
    edgeCoordinate k σ B n 1 2 (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (CoefficientJet.shortStepRight p) := by
  have h1 := DFunLike.congr_fun (actualShort_eval k σ B n) p
  have h0 := DFunLike.congr_fun (frozenShort_eval k σ B n) p
  change edgeCoordinate k σ B n 1 2 (Ideal.Quotient.mk _ p) =
    evaluateShort k σ B n (point1 k B).toRingHom p at h1
  change Ideal.Quotient.mk _ (CoefficientJet.shortStepRight p) =
    evaluateShort k σ B n (point0 k B).toRingHom p at h0
  rw [h1,h0]
  exact congrArg (MixedTripleCoordinates.etaleTripleCoordinateEquiv k σ B n)
    (middle_coefficients_agree_on_top k B (fun i : σ => algebraMap (P k σ) B (X i)) n p hp)


theorem actualFirst_eval (n : ℕ) :
    (edgeCoordinate k σ B n 0 1).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk _).comp (CoefficientJet.shortStepLeft (R := B) (σ := σ)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro b
    rw [RingHom.comp_apply, constant_on_01, RingHom.comp_apply]
    change _ = Ideal.Quotient.mk _ (CoefficientJet.shortStepLeft (C b))
    rw [CoefficientJet.shortStepLeft, MvPolynomial.aeval_C]
    rfl
  · intro i
    rw [RingHom.comp_apply, step_on_01, RingHom.comp_apply]
    change _ = Ideal.Quotient.mk _ (CoefficientJet.shortStepLeft (X i))
    rw [CoefficientJet.shortStepLeft, MvPolynomial.aeval_X]

theorem actualLong_eval (n : ℕ) :
    (edgeCoordinate k σ B n 0 2).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk _).comp (CoefficientJet.longStep (R := B) (σ := σ)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro b
    rw [RingHom.comp_apply, constant_on_02, RingHom.comp_apply]
    change _ = Ideal.Quotient.mk _ (CoefficientJet.longStep (C b))
    rw [CoefficientJet.longStep, MvPolynomial.aeval_C]
    rfl
  · intro i
    rw [RingHom.comp_apply, step_on_02, RingHom.comp_apply]
    change _ = Ideal.Quotient.mk _ (CoefficientJet.longStep (X i))
    rw [CoefficientJet.longStep, MvPolynomial.aeval_X]

open Classical in
theorem etale_leading_additive_zero [Algebra ℚ B] (n : ℕ) (hn : 1 < n)
    (p : MvPolynomial σ B) (hp : p.IsHomogeneous n)
    (h : edgeCoordinate k σ B n 0 2 (Ideal.Quotient.mk _ p) =
      edgeCoordinate k σ B n 0 1 (Ideal.Quotient.mk _ p) +
      edgeCoordinate k σ B n 1 2 (Ideal.Quotient.mk _ p)) :
    p = 0 := by
  have h01 := DFunLike.congr_fun (actualFirst_eval k σ B n) p
  have h02 := DFunLike.congr_fun (actualLong_eval k σ B n) p
  change edgeCoordinate k σ B n 0 1 (Ideal.Quotient.mk _ p) =
    Ideal.Quotient.mk _ (CoefficientJet.shortStepLeft p) at h01
  change edgeCoordinate k σ B n 0 2 (Ideal.Quotient.mk _ p) =
    Ideal.Quotient.mk _ (CoefficientJet.longStep p) at h02
  rw [h02, h01, actualShort_equals_frozen_on_top k σ B n p hp, ← map_add] at h
  exact CoefficientJet.homogeneous_eq_zero_of_additive_mod n hn p hp h


open Classical in
/-- A quadratic leading class on the actual three faces has nonzero
mixed additivity defect. The two short faces cannot account for the long one. -/
theorem quadratic_leading_control (i : σ) :
    let q : MvPolynomial σ B := X i ^ 2
    let d := Finsupp.single (Sum.inl i : σ ⊕ σ) 1 +
      Finsupp.single (Sum.inr i : σ ⊕ σ) 1
    CoefficientJet.lowCoeff B (σ ⊕ σ) 3 d
      (by dsimp [d]; rw [Finsupp.degree_add, Finsupp.degree_single, Finsupp.degree_single]; decide)
      (edgeCoordinate k σ B 2 0 2 (Ideal.Quotient.mk _ q) -
        (edgeCoordinate k σ B 2 0 1 (Ideal.Quotient.mk _ q) +
          edgeCoordinate k σ B 2 1 2 (Ideal.Quotient.mk _ q))) = 2 := by
  dsimp only
  let d := Finsupp.single (Sum.inl i : σ ⊕ σ) 1 +
      Finsupp.single (Sum.inr i : σ ⊕ σ) 1
  let x : MvPolynomial (σ ⊕ σ) B := X (Sum.inl i)
  let y : MvPolynomial (σ ⊕ σ) B := X (Sum.inr i)
  have face (a b : Fin 3) :
      edgeCoordinate k σ B 2 a b (Ideal.Quotient.mk _ (X i ^ 2)) =
        (edgeCoordinate k σ B 2 a b (Ideal.Quotient.mk _ (X i)))^2 := by
    rw [map_pow, map_pow]
  rw [face, face, face, step_on_02, step_on_01, step_on_12, ← map_pow, ← map_pow,
    ← map_pow, ← map_add, ← map_sub]
  change MvPolynomial.coeff d ((x + y)^2 - (x^2 + y^2)) = 2
  rw [show (x+y)^2 - (x^2+y^2) = 2 * (x*y) by ring]
  change MvPolynomial.coeff d (C (2:B) * (x*y)) = 2
  have e : x*y = monomial d 1 := by
    dsimp only [x, y]
    rw [MvPolynomial.X, MvPolynomial.X, monomial_mul, mul_one]
  rw [MvPolynomial.coeff_C_mul, e, coeff_monomial, if_pos rfl, mul_one]

end
end GLCJet.EtalePolynomialFaces
