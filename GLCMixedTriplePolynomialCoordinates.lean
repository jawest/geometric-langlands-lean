import GLCMixedPairPolynomialCoordinates
import GLCEtaleTripleMixedIdeal
import Mathlib.Tactic.Abel
open Algebra TensorProduct MvPolynomial
namespace GLCJet.MixedTripleCoordinates
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 4
set_option maxRecDepth 2400
variable (k : Type u) [CommRing k] (σ : Type u)
abbrev A := MvPolynomial σ k
variable (B : Type u) [CommRing B] [Algebra k B] [Algebra (A k σ) B]
abbrev T := B ⊗[k] (A k σ ⊗[k] A k σ)
abbrev D := MvPolynomial (σ ⊕ σ) B
def right1 : A k σ →ₐ[k] D σ B :=
  MvPolynomial.aeval (fun i => C (algebraMap (A k σ) B (X i)) + X (Sum.inl i))

def right2 : A k σ →ₐ[k] D σ B :=
  MvPolynomial.aeval (fun i => C (algebraMap (A k σ) B (X i)) + X (Sum.inl i) + X (Sum.inr i))

def coordinates : T k σ B →ₐ[B] D σ B :=
  Algebra.TensorProduct.lift (Algebra.ofId B (D σ B))
    (GLCJet.SecondDiagonal.twoMap k (A k σ) (right1 k σ B) (right2 k σ B))
    (fun _ _ => Commute.all _ _)
abbrev p0 := EtaleTensor.mixedPoint0 k (A k σ) B
def p1 : A k σ →ₐ[k] T k σ B :=
  Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
def p2 : A k σ →ₐ[k] T k σ B :=
  Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
omit [Algebra (A k σ) B] in
theorem points_multiply (a : B) (b c : A k σ) :
    p0 k σ B a * (p1 k σ B b * p2 k σ B c) = a ⊗ₜ[k] (b ⊗ₜ[k] c) := by
  change (a ⊗ₜ[k] ((1 : A k σ) ⊗ₜ[k] (1 : A k σ))) *
    (((1 : B) ⊗ₜ[k] (b ⊗ₜ[k] (1 : A k σ))) *
     ((1 : B) ⊗ₜ[k] ((1 : A k σ) ⊗ₜ[k] c))) = _
  simp only [tmul_mul_tmul, mul_one, one_mul]

def step01 (i : σ) : T k σ B := p1 k σ B (X i) - p0 k σ B (algebraMap (A k σ) B (X i))
def step12 (i : σ) : T k σ B := p2 k σ B (X i) - p1 k σ B (X i)

def fromCoordinates : D σ B →ₐ[B] T k σ B :=
  MvPolynomial.aeval (Sum.elim (step01 k σ B) (step12 k σ B))
theorem eval_point0 (a : B) : coordinates k σ B (p0 k σ B a) = C a := by
  change coordinates k σ B (a ⊗ₜ[k] ((1 : A k σ) ⊗ₜ[k] (1 : A k σ))) = _
  rw [coordinates, Algebra.TensorProduct.lift_tmul, GLCJet.SecondDiagonal.twoMap_tmul,
    map_one, map_one, mul_one, mul_one]
  rfl
theorem eval_point1 (a : A k σ) : coordinates k σ B (p1 k σ B a) = right1 k σ B a := by
  change coordinates k σ B ((1 : B) ⊗ₜ[k] (a ⊗ₜ[k] (1 : A k σ))) = _
  rw [coordinates, Algebra.TensorProduct.lift_tmul, GLCJet.SecondDiagonal.twoMap_tmul,
    map_one, map_one, mul_one, one_mul]
theorem eval_point2 (a : A k σ) : coordinates k σ B (p2 k σ B a) = right2 k σ B a := by
  change coordinates k σ B ((1 : B) ⊗ₜ[k] ((1 : A k σ) ⊗ₜ[k] a)) = _
  rw [coordinates, Algebra.TensorProduct.lift_tmul, GLCJet.SecondDiagonal.twoMap_tmul,
    map_one, map_one, one_mul, one_mul]

theorem coord_step01 (i : σ) :
    coordinates k σ B (step01 k σ B i) = X (Sum.inl i) := by
  rw [step01, map_sub, eval_point1, eval_point0, right1, MvPolynomial.aeval_X]
  abel
theorem coord_step12 (i : σ) :
    coordinates k σ B (step12 k σ B i) = X (Sum.inr i) := by
  rw [step12, map_sub, eval_point2, eval_point1, right2, right1,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  abel

theorem inverse_C (a : B) : fromCoordinates k σ B (C a) = p0 k σ B a := by
  rw [fromCoordinates, MvPolynomial.aeval_C]
  rfl
theorem inverse_right1 :
    ((fromCoordinates k σ B).restrictScalars k).comp (right1 k σ B) = p1 k σ B := by
  apply MvPolynomial.algHom_ext
  intro i
  change fromCoordinates k σ B (right1 k σ B (X i)) = _
  rw [right1, MvPolynomial.aeval_X, map_add, inverse_C, fromCoordinates,
    MvPolynomial.aeval_X]
  change p0 k σ B (algebraMap (A k σ) B (X i)) + step01 k σ B i = _
  rw [step01]
  abel
theorem inverse_right2 :
    ((fromCoordinates k σ B).restrictScalars k).comp (right2 k σ B) = p2 k σ B := by
  apply MvPolynomial.algHom_ext
  intro i
  change fromCoordinates k σ B (right2 k σ B (X i)) = _
  rw [right2, MvPolynomial.aeval_X, map_add, map_add, inverse_C, fromCoordinates,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  change p0 k σ B (algebraMap (A k σ) B (X i)) + step01 k σ B i + step12 k σ B i = _
  rw [step01,step12]
  abel
theorem inverse_coordinates :
    (fromCoordinates k σ B).comp (coordinates k σ B) = AlgHom.id B (T k σ B) := by
  apply Algebra.TensorProduct.ext'
  intro a bc
  induction bc using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    change fromCoordinates k σ B (coordinates k σ B (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = _
    rw [← points_multiply]
    simp only [map_mul, eval_point0, eval_point1, eval_point2, inverse_C, AlgHom.id_apply]
    exact congrArg (p0 k σ B a * ·) (congrArg₂ (· * ·)
      (AlgHom.congr_fun (inverse_right1 k σ B) b) (AlgHom.congr_fun (inverse_right2 k σ B) c))
  | add b c hb hc =>
    simpa only [tmul_add, map_add] using congrArg₂ (· + ·) hb hc
theorem coordinates_inverse :
    (coordinates k σ B).comp (fromCoordinates k σ B) = AlgHom.id B (D σ B) := by
  apply MvPolynomial.algHom_ext
  intro j
  change coordinates k σ B (fromCoordinates k σ B (X j)) = X j
  rw [fromCoordinates, MvPolynomial.aeval_X]
  cases j with
  | inl i => exact coord_step01 k σ B i
  | inr i => exact coord_step12 k σ B i
def tripleEquiv : T k σ B ≃ₐ[B] D σ B where
  __ := coordinates k σ B
  invFun := fromCoordinates k σ B
  left_inv := AlgHom.congr_fun (inverse_coordinates k σ B)
  right_inv := AlgHom.congr_fun (coordinates_inverse k σ B)

variable [IsScalarTower k (A k σ) B]

theorem evaluation_mixedFold :
    ((MixedPairCoordinates.evaluationZero (σ ⊕ σ) B).comp (coordinates k σ B)).restrictScalars k =
      EtaleTensor.tripleMixedFold k (A k σ) B := by
  let ev := MixedPairCoordinates.evaluationZero (σ ⊕ σ) B
  have h1 : (ev.restrictScalars k).comp (right1 k σ B) = IsScalarTower.toAlgHom k (A k σ) B := by
    apply MvPolynomial.algHom_ext
    intro i
    change ev (right1 k σ B (X i)) = algebraMap (A k σ) B (X i)
    rw [right1, MvPolynomial.aeval_X, map_add]
    simp [ev, MixedPairCoordinates.evaluationZero]
  have h2 : (ev.restrictScalars k).comp (right2 k σ B) = IsScalarTower.toAlgHom k (A k σ) B := by
    apply MvPolynomial.algHom_ext
    intro i
    change ev (right2 k σ B (X i)) = algebraMap (A k σ) B (X i)
    rw [right2, MvPolynomial.aeval_X, map_add, map_add]
    simp [ev, MixedPairCoordinates.evaluationZero]
  apply Algebra.TensorProduct.ext'
  intro a bc
  induction bc using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    change ev (coordinates k σ B (a ⊗ₜ[k] (b ⊗ₜ[k] c))) =
      EtaleTensor.tripleMixedFold k (A k σ) B (a ⊗ₜ[k] (b ⊗ₜ[k] c))
    rw [EtaleTensor.triple_mixedFold_tmul, ← points_multiply]
    simp only [map_mul, eval_point0, eval_point1, eval_point2]
    rw [show ev (right1 k σ B b) = algebraMap (A k σ) B b from AlgHom.congr_fun h1 b,
      show ev (right2 k σ B c) = algebraMap (A k σ) B c from AlgHom.congr_fun h2 c]
    exact congrArg (fun z => z * (algebraMap (A k σ) B b * algebraMap (A k σ) B c))
      (MvPolynomial.aeval_C _ _)
  | add b c hb hc =>
    simpa only [tmul_add, map_add] using congrArg₂ (· + ·) hb hc

abbrev variablesIdeal : Ideal (D σ B) := MixedPairCoordinates.variablesIdeal (σ ⊕ σ) B

theorem coordinate_ideal :
    Ideal.map (coordinates k σ B).toRingHom (EtaleTensor.tripleLeftMixedIdeal k (A k σ) B) =
      variablesIdeal σ B := by
  have hcomap : Ideal.comap (coordinates k σ B).toRingHom (variablesIdeal σ B) =
      EtaleTensor.tripleLeftMixedIdeal k (A k σ) B := by
    rw [variablesIdeal, ← MixedPairCoordinates.ker_evaluationZero, RingHom.comap_ker]
    change RingHom.ker (((MixedPairCoordinates.evaluationZero (σ ⊕ σ) B).comp
      (coordinates k σ B)).restrictScalars k).toRingHom = _
    rw [evaluation_mixedFold]
    rfl
  rw [← hcomap]
  exact Ideal.map_comap_of_surjective _ (tripleEquiv k σ B).surjective _

def mixedTruncatedCoordinateEquiv (n : ℕ) :
    ((B ⊗[k] (A k σ ⊗[k] A k σ)) ⧸ (EtaleTensor.tripleLeftMixedIdeal k (A k σ) B)^(n+1)) ≃+*
      (D σ B ⧸ (variablesIdeal σ B)^(n+1)) :=
  Ideal.quotientEquiv _ _ (tripleEquiv k σ B).toRingEquiv (by
    rw [Ideal.map_pow]
    exact congrArg (fun I : Ideal (D σ B) => I^(n+1)) (coordinate_ideal k σ B).symm)

theorem mixedTruncatedCoordinate_repr (n : ℕ) (x : T k σ B) :
    mixedTruncatedCoordinateEquiv k σ B n (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (coordinates k σ B x) := rfl

open SecondDiagonal
variable [Algebra.FormallyEtale (A k σ) B]

/-- Actual three-point jets over a formally étale polynomial chart, with
two successive differences and coefficients at point zero. -/
def etaleTripleCoordinateEquiv (n : ℕ) :
    (Three k B ⧸ (totalIdeal k B)^(n+1)) ≃+*
      (D σ B ⧸ (variablesIdeal σ B)^(n+1)) :=
  (EtaleTensor.leftTripleJetRingEquiv k (A k σ) B n).symm.trans
    (mixedTruncatedCoordinateEquiv k σ B n)

theorem etaleTripleCoordinate_replace (n : ℕ) (x : T k σ B) :
    etaleTripleCoordinateEquiv k σ B n
      (Ideal.Quotient.mk _ (EtaleTensor.replaceAwayFromLeft k (A k σ) B x)) =
      Ideal.Quotient.mk _ (coordinates k σ B x) := by
  change (mixedTruncatedCoordinateEquiv k σ B n) ((EtaleTensor.leftTripleJetRingEquiv k (A k σ) B n).symm
    ((EtaleTensor.leftTripleJetRingEquiv k (A k σ) B n) (Ideal.Quotient.mk _ x))) = _
  rw [RingEquiv.symm_apply_apply, mixedTruncatedCoordinate_repr]

theorem etaleTripleCoordinate_step01 (n : ℕ) (i : σ) :
    etaleTripleCoordinateEquiv k σ B n (Ideal.Quotient.mk _
      (point1 k B (algebraMap (A k σ) B (X i)) - point0 k B (algebraMap (A k σ) B (X i)))) =
      Ideal.Quotient.mk _ (X (Sum.inl i)) := by
  have h := etaleTripleCoordinate_replace k σ B n (step01 k σ B i)
  rw [coord_step01] at h
  rwa [step01, map_sub, show p1 k σ B (X i) = (1:B) ⊗ₜ[k] (X i ⊗ₜ[k] (1 : A k σ)) from rfl,
    show p0 k σ B (algebraMap (A k σ) B (X i)) =
      algebraMap (A k σ) B (X i) ⊗ₜ[k] ((1 : A k σ) ⊗ₜ[k] (1 : A k σ)) from rfl,
    EtaleTensor.replaceAwayFromLeft_tmul, EtaleTensor.replaceAwayFromLeft_tmul, map_one] at h

theorem etaleTripleCoordinate_step12 (n : ℕ) (i : σ) :
    etaleTripleCoordinateEquiv k σ B n (Ideal.Quotient.mk _
      (point2 k B (algebraMap (A k σ) B (X i)) - point1 k B (algebraMap (A k σ) B (X i)))) =
      Ideal.Quotient.mk _ (X (Sum.inr i)) := by
  have h := etaleTripleCoordinate_replace k σ B n (step12 k σ B i)
  rw [coord_step12] at h
  rwa [step12, map_sub, show p2 k σ B (X i) = (1:B) ⊗ₜ[k] ((1 : A k σ) ⊗ₜ[k] X i) from rfl,
    show p1 k σ B (X i) = (1:B) ⊗ₜ[k] (X i ⊗ₜ[k] (1 : A k σ)) from rfl,
    EtaleTensor.replaceAwayFromLeft_tmul, EtaleTensor.replaceAwayFromLeft_tmul, map_one] at h

open Classical in
/-- At first order, the difference of the two successive steps has
opposite, nonvanishing signed reads in their two independent directions. -/
theorem etaleTripleCoordinate_step_contrast (i : σ) :
    let a := algebraMap (A k σ) B (X i)
    let z := etaleTripleCoordinateEquiv k σ B 1
      (Ideal.Quotient.mk _ (point1 k B a - point0 k B a)
        - Ideal.Quotient.mk _ (point2 k B a - point1 k B a))
    CoefficientJet.lowCoeff B (σ ⊕ σ) 2 (Finsupp.single (Sum.inl i) 1)
      (by simp [Finsupp.degree_single]) z = 1 ∧
    CoefficientJet.lowCoeff B (σ ⊕ σ) 2 (Finsupp.single (Sum.inr i) 1)
      (by simp [Finsupp.degree_single]) z = -1 := by
  dsimp only
  rw [map_sub, etaleTripleCoordinate_step01, etaleTripleCoordinate_step12, ← map_sub]
  change MvPolynomial.coeff (Finsupp.single (Sum.inl i) 1)
      (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (σ ⊕ σ) B) = 1 ∧
    MvPolynomial.coeff (Finsupp.single (Sum.inr i) 1)
      (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (σ ⊕ σ) B) = -1
  simp [MvPolynomial.coeff_X, eq_comm]

end
end GLCJet.MixedTripleCoordinates
