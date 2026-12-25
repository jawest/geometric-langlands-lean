import GLCPolynomialJetCoordinates
import GLCTripleJetsGenerators
import Mathlib.Tactic.Abel

open Algebra TensorProduct MvPolynomial
namespace GLCJet.TripleCoordinates
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2400
variable (k : Type u) [CommRing k] (σ : Type v)
abbrev A := MvPolynomial σ k
abbrev T := GLCJet.SecondDiagonal.Three k (A k σ)
abbrev D := MvPolynomial (σ ⊕ σ) (A k σ)

def right1 : A k σ →ₐ[k] D k σ :=
  MvPolynomial.aeval (fun i => C (X i) + X (Sum.inl i))

def right2 : A k σ →ₐ[k] D k σ :=
  MvPolynomial.aeval (fun i => C (X i) + X (Sum.inl i) + X (Sum.inr i))

def coordinates : T k σ →ₐ[A k σ] D k σ :=
  Algebra.TensorProduct.lift (Algebra.ofId (A k σ) (D k σ))
    (GLCJet.SecondDiagonal.twoMap k (A k σ) (right1 k σ) (right2 k σ))
    (fun _ _ => Commute.all _ _)

abbrev p0 := GLCJet.SecondDiagonal.point0 k (A k σ)
abbrev p1 := GLCJet.SecondDiagonal.point1 k (A k σ)
abbrev p2 := GLCJet.SecondDiagonal.point2 k (A k σ)

def step01 (i : σ) : T k σ := p1 k σ (X i) - p0 k σ (X i)
def step12 (i : σ) : T k σ := p2 k σ (X i) - p1 k σ (X i)

def fromCoordinates : D k σ →ₐ[A k σ] T k σ :=
  MvPolynomial.aeval (Sum.elim (step01 k σ) (step12 k σ))

theorem eval_point0 (a : A k σ) : coordinates k σ (p0 k σ a) = C a := by
  change coordinates k σ (a ⊗ₜ[k] ((1 : A k σ) ⊗ₜ[k] (1 : A k σ))) = _
  rw [coordinates, Algebra.TensorProduct.lift_tmul, GLCJet.SecondDiagonal.twoMap_tmul,
    map_one, map_one, mul_one, mul_one]
  rfl

theorem eval_point1 (a : A k σ) : coordinates k σ (p1 k σ a) = right1 k σ a := by
  change coordinates k σ ((1 : A k σ) ⊗ₜ[k] (a ⊗ₜ[k] (1 : A k σ))) = _
  rw [coordinates, Algebra.TensorProduct.lift_tmul, GLCJet.SecondDiagonal.twoMap_tmul,
    map_one, map_one, mul_one, one_mul]

theorem eval_point2 (a : A k σ) : coordinates k σ (p2 k σ a) = right2 k σ a := by
  change coordinates k σ ((1 : A k σ) ⊗ₜ[k] ((1 : A k σ) ⊗ₜ[k] a)) = _
  rw [coordinates, Algebra.TensorProduct.lift_tmul, GLCJet.SecondDiagonal.twoMap_tmul,
    map_one, map_one, one_mul, one_mul]

theorem coord_step01 (i : σ) :
    coordinates k σ (step01 k σ i) = X (Sum.inl i) := by
  rw [step01, map_sub, eval_point1, eval_point0, right1, MvPolynomial.aeval_X]
  abel

theorem coord_step12 (i : σ) :
    coordinates k σ (step12 k σ i) = X (Sum.inr i) := by
  rw [step12, map_sub, eval_point2, eval_point1, right2, right1,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  abel

theorem inverse_C (a : A k σ) : fromCoordinates k σ (C a) = p0 k σ a := by
  rw [fromCoordinates, MvPolynomial.aeval_C]
  rfl

theorem inverse_right1 :
    ((fromCoordinates k σ).restrictScalars k).comp (right1 k σ) = p1 k σ := by
  apply MvPolynomial.algHom_ext
  intro i
  change fromCoordinates k σ (right1 k σ (X i)) = _
  rw [right1, MvPolynomial.aeval_X, map_add, inverse_C, fromCoordinates,
    MvPolynomial.aeval_X]
  change p0 k σ (X i) + step01 k σ i = _
  rw [step01]
  abel

theorem inverse_right2 :
    ((fromCoordinates k σ).restrictScalars k).comp (right2 k σ) = p2 k σ := by
  apply MvPolynomial.algHom_ext
  intro i
  change fromCoordinates k σ (right2 k σ (X i)) = _
  rw [right2, MvPolynomial.aeval_X, map_add, map_add, inverse_C, fromCoordinates,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  change p0 k σ (X i) + step01 k σ i + step12 k σ i = _
  rw [step01,step12]
  abel

theorem inverse_coordinates :
    (fromCoordinates k σ).comp (coordinates k σ) = AlgHom.id (A k σ) (T k σ) := by
  apply Algebra.TensorProduct.ext'
  intro a bc
  induction bc using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    change fromCoordinates k σ (coordinates k σ (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = _
    rw [← GLCJet.SecondDiagonal.points_multiply]
    simp only [map_mul, eval_point0, eval_point1, eval_point2, inverse_C, AlgHom.id_apply]
    exact congrArg (p0 k σ a * ·) (congrArg₂ (· * ·)
      (AlgHom.congr_fun (inverse_right1 k σ) b) (AlgHom.congr_fun (inverse_right2 k σ) c))
  | add b c hb hc =>
    simpa only [tmul_add, map_add] using congrArg₂ (· + ·) hb hc

theorem coordinates_inverse :
    (coordinates k σ).comp (fromCoordinates k σ) = AlgHom.id (A k σ) (D k σ) := by
  apply MvPolynomial.algHom_ext
  intro j
  change coordinates k σ (fromCoordinates k σ (X j)) = X j
  rw [fromCoordinates, MvPolynomial.aeval_X]
  cases j with
  | inl i => exact coord_step01 k σ i
  | inr i => exact coord_step12 k σ i

def tripleEquiv : T k σ ≃ₐ[A k σ] D k σ where
  __ := coordinates k σ
  invFun := fromCoordinates k σ
  left_inv := AlgHom.congr_fun (inverse_coordinates k σ)
  right_inv := AlgHom.congr_fun (coordinates_inverse k σ)

end
end GLCJet.TripleCoordinates
