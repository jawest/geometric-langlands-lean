import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import GLCSecondJetsDiagonal

open Algebra TensorProduct
namespace GLCJet.PolyCoordinates
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2400

variable (k : Type u) [CommRing k] (σ : Type v)
abbrev P := MvPolynomial σ k
abbrev Differ := MvPolynomial σ (P k σ)
abbrev Pair := P k σ ⊗[k] P k σ

def lawLeft : P k σ →ₐ[P k σ] Differ k σ :=
  Algebra.ofId (P k σ) (Differ k σ)

def lawRight : P k σ →ₐ[k] Differ k σ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i)

def diagonalCoordinate : Pair k σ →ₐ[P k σ] Differ k σ :=
  Algebra.TensorProduct.lift (lawLeft k σ) (lawRight k σ) (fun _ _ => Commute.all _ _)

def lower : P k σ →ₐ[k] Pair k σ := Algebra.TensorProduct.includeLeft
def upper : P k σ →ₐ[k] Pair k σ := Algebra.TensorProduct.includeRight

def difference (i : σ) : Pair k σ :=
  upper k σ (MvPolynomial.X i) - lower k σ (MvPolynomial.X i)

def inverseCoordinate : Differ k σ →ₐ[P k σ] Pair k σ :=
  MvPolynomial.aeval (difference k σ)

theorem diagonalCoordinate_lower (p : P k σ) :
    diagonalCoordinate k σ (lower k σ p) = MvPolynomial.C p := by
  change diagonalCoordinate k σ (p ⊗ₜ[k] (1 : P k σ)) = _
  rw [diagonalCoordinate, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

theorem diagonalCoordinate_upper (p : P k σ) :
    diagonalCoordinate k σ (upper k σ p) = lawRight k σ p := by
  change diagonalCoordinate k σ ((1 : P k σ) ⊗ₜ[k] p) = _
  rw [diagonalCoordinate, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

theorem diagonalCoordinate_diff (i : σ) :
    diagonalCoordinate k σ (difference k σ i) = MvPolynomial.X i := by
  rw [difference, map_sub, diagonalCoordinate_lower, diagonalCoordinate_upper,
    lawRight, MvPolynomial.aeval_X]
  abel

theorem inverseCoordinate_C (p : P k σ) :
    inverseCoordinate k σ (MvPolynomial.C p) = lower k σ p := by
  rw [inverseCoordinate, MvPolynomial.aeval_C]
  rfl

theorem inverseCoordinate_right :
    ((inverseCoordinate k σ).restrictScalars k).comp (lawRight k σ) = upper k σ := by
  apply MvPolynomial.algHom_ext
  intro i
  change inverseCoordinate k σ (lawRight k σ (MvPolynomial.X i)) = _
  rw [lawRight, MvPolynomial.aeval_X, map_add, inverseCoordinate_C,
    inverseCoordinate, MvPolynomial.aeval_X, difference]
  abel

theorem inverse_diagonal : (inverseCoordinate k σ).comp (diagonalCoordinate k σ) =
    AlgHom.id (P k σ) (Pair k σ) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  have h : a ⊗ₜ[k] b = lower k σ a * upper k σ b := by
    change a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : P k σ)) * ((1 : P k σ) ⊗ₜ[k] b)
    simp [tmul_mul_tmul]
  change inverseCoordinate k σ (diagonalCoordinate k σ (a ⊗ₜ[k] b)) = _
  rw [h, map_mul, diagonalCoordinate_lower, diagonalCoordinate_upper, map_mul, inverseCoordinate_C]
  exact congrArg (lower k σ a * ·) (AlgHom.congr_fun (inverseCoordinate_right k σ) b)

theorem diagonal_inverse : (diagonalCoordinate k σ).comp (inverseCoordinate k σ) =
    AlgHom.id (P k σ) (Differ k σ) := by
  apply MvPolynomial.algHom_ext
  intro i
  change diagonalCoordinate k σ (inverseCoordinate k σ (MvPolynomial.X i)) = MvPolynomial.X i
  rw [inverseCoordinate, MvPolynomial.aeval_X, diagonalCoordinate_diff]

def coordinateEquiv : Pair k σ ≃ₐ[P k σ] Differ k σ where
  __ := diagonalCoordinate k σ
  invFun := inverseCoordinate k σ
  left_inv := AlgHom.congr_fun (inverse_diagonal k σ)
  right_inv := AlgHom.congr_fun (diagonal_inverse k σ)

def evaluationZero : Differ k σ →ₐ[P k σ] P k σ := MvPolynomial.aeval (fun _ : σ => 0)

def variablesIdeal : Ideal (Differ k σ) := Ideal.span (Set.range MvPolynomial.X)

theorem ker_evaluationZero : RingHom.ker (evaluationZero k σ).toRingHom = variablesIdeal k σ := by
  let q := Ideal.Quotient.mkₐ (P k σ) (variablesIdeal k σ)
  have hX i : q (MvPolynomial.X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have h : q = (Algebra.ofId (P k σ) _).comp (evaluationZero k σ) := by
    apply MvPolynomial.algHom_ext
    intro i
    change q (MvPolynomial.X i) = algebraMap (P k σ) _ (MvPolynomial.aeval (fun _ : σ => 0) (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X, map_zero, hX]
  apply le_antisymm
  · intro p hp
    have e : evaluationZero k σ p = 0 := hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [h, AlgHom.comp_apply, e, map_zero]
  · rw [variablesIdeal, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact MvPolynomial.aeval_X _ _

theorem evaluation_diagonal :
    (evaluationZero k σ).comp (diagonalCoordinate k σ) =
      Algebra.TensorProduct.lmul'' k := by
  have hu : ((evaluationZero k σ).restrictScalars k).comp (lawRight k σ) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change evaluationZero k σ (lawRight k σ (MvPolynomial.X i)) = MvPolynomial.X i
    rw [lawRight, MvPolynomial.aeval_X, map_add, evaluationZero, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, add_zero]
    rfl
  apply Algebra.TensorProduct.ext'
  intro a b
  change evaluationZero k σ (diagonalCoordinate k σ (a ⊗ₜ[k] b)) = a*b
  rw [diagonalCoordinate, Algebra.TensorProduct.lift_tmul, map_mul]
  change (evaluationZero k σ) (MvPolynomial.C a) * (evaluationZero k σ) (lawRight k σ b) = _
  rw [show evaluationZero k σ (lawRight k σ b) = b from AlgHom.congr_fun hu b,
    evaluationZero, MvPolynomial.aeval_C]
  rfl

theorem coordinate_ideal :
    Ideal.map (diagonalCoordinate k σ).toRingHom (KaehlerDifferential.ideal k (P k σ)) = variablesIdeal k σ := by
  have hcomap : Ideal.comap (diagonalCoordinate k σ).toRingHom (variablesIdeal k σ) =
      KaehlerDifferential.ideal k (P k σ) := by
    rw [← ker_evaluationZero, RingHom.comap_ker]
    change RingHom.ker ((evaluationZero k σ).comp (diagonalCoordinate k σ)).toRingHom = _
    rw [evaluation_diagonal]
    rfl
  rw [← hcomap]
  exact Ideal.map_comap_of_surjective _ (coordinateEquiv k σ).surjective _

/-- In polynomial coordinates, the actual n-th infinitesimal diagonal
is the polynomial ring in signed coordinate differences modulo the
(n+1)-st power of its variable ideal. -/
def truncatedCoordinateEquiv (n : ℕ) :
    (Pair k σ ⧸ (KaehlerDifferential.ideal k (P k σ))^(n+1)) ≃+*
      (Differ k σ ⧸ (variablesIdeal k σ)^(n+1)) :=
  Ideal.quotientEquiv _ _ (coordinateEquiv k σ).toRingEquiv (by
    rw [Ideal.map_pow]
    exact congrArg (fun I : Ideal (Differ k σ) => I^(n+1)) (coordinate_ideal k σ).symm)

theorem truncatedCoordinate_repr (n : ℕ) (p : Pair k σ) :
    truncatedCoordinateEquiv k σ n (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (diagonalCoordinate k σ p) := rfl

theorem truncatedCoordinate_signed (n : ℕ) (i : σ) :
    truncatedCoordinateEquiv k σ n (Ideal.Quotient.mk _ (difference k σ i)) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  rw [truncatedCoordinate_repr, diagonalCoordinate_diff]

theorem truncatedCoordinate_right_X (n : ℕ) (i : σ) :
    truncatedCoordinateEquiv k σ n
      (Ideal.Quotient.mk _ (upper k σ (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i) := by
  rw [truncatedCoordinate_repr, diagonalCoordinate_upper, lawRight, MvPolynomial.aeval_X]


end
end GLCJet.PolyCoordinates
