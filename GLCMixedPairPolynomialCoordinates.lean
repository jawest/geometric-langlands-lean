import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import GLCEtaleLeftJetFaces
import GLCJetLowCoefficient

open Algebra TensorProduct
namespace GLCJet.MixedPairCoordinates
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2400

variable (k : Type u) [CommRing k] (σ : Type u)
abbrev P := MvPolynomial σ k
variable (B : Type u) [CommRing B] [Algebra k B] [Algebra (P k σ) B]
abbrev Differ := MvPolynomial σ B
abbrev Pair := B ⊗[k] P k σ

def lawLeft : B →ₐ[B] Differ σ B :=
  Algebra.ofId B (Differ σ B)

def lawRight : P k σ →ₐ[k] Differ σ B :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (algebraMap (P k σ) B (MvPolynomial.X i)) + MvPolynomial.X i)

def diagonalCoordinate : Pair k σ B →ₐ[B] Differ σ B :=
  Algebra.TensorProduct.lift (lawLeft σ B) (lawRight k σ B) (fun _ _ => Commute.all _ _)

def lower : B →ₐ[k] Pair k σ B := Algebra.TensorProduct.includeLeft
def upper : P k σ →ₐ[k] Pair k σ B := Algebra.TensorProduct.includeRight

def difference (i : σ) : Pair k σ B :=
  upper k σ B (MvPolynomial.X i) - lower k σ B (algebraMap (P k σ) B (MvPolynomial.X i))

def inverseCoordinate : Differ σ B →ₐ[B] Pair k σ B :=
  MvPolynomial.aeval (difference k σ B)

theorem diagonalCoordinate_lower (p : B) :
    diagonalCoordinate k σ B (lower k σ B p) = MvPolynomial.C p := by
  change diagonalCoordinate k σ B (p ⊗ₜ[k] (1 : P k σ)) = _
  rw [diagonalCoordinate, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

theorem diagonalCoordinate_upper (p : P k σ) :
    diagonalCoordinate k σ B (upper k σ B p) = lawRight k σ B p := by
  change diagonalCoordinate k σ B ((1 : B) ⊗ₜ[k] p) = _
  rw [diagonalCoordinate, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

theorem diagonalCoordinate_diff (i : σ) :
    diagonalCoordinate k σ B (difference k σ B i) = MvPolynomial.X i := by
  rw [difference, map_sub, diagonalCoordinate_lower, diagonalCoordinate_upper,
    lawRight, MvPolynomial.aeval_X]
  abel

theorem inverseCoordinate_C (p : B) :
    inverseCoordinate k σ B (MvPolynomial.C p) = lower k σ B p := by
  rw [inverseCoordinate, MvPolynomial.aeval_C]
  rfl

theorem inverseCoordinate_right :
    ((inverseCoordinate k σ B).restrictScalars k).comp (lawRight k σ B) = upper k σ B := by
  apply MvPolynomial.algHom_ext
  intro i
  change inverseCoordinate k σ B (lawRight k σ B (MvPolynomial.X i)) = _
  rw [lawRight, MvPolynomial.aeval_X, map_add, inverseCoordinate_C,
    inverseCoordinate, MvPolynomial.aeval_X, difference]
  abel

theorem inverse_diagonal : (inverseCoordinate k σ B).comp (diagonalCoordinate k σ B) =
    AlgHom.id B (Pair k σ B) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  have h : a ⊗ₜ[k] b = lower k σ B a * upper k σ B b := by
    change a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : P k σ)) * ((1 : B) ⊗ₜ[k] b)
    simp [tmul_mul_tmul]
  change inverseCoordinate k σ B (diagonalCoordinate k σ B (a ⊗ₜ[k] b)) = _
  rw [h, map_mul, diagonalCoordinate_lower, diagonalCoordinate_upper, map_mul, inverseCoordinate_C]
  exact congrArg (lower k σ B a * ·) (AlgHom.congr_fun (inverseCoordinate_right k σ B) b)

theorem diagonal_inverse : (diagonalCoordinate k σ B).comp (inverseCoordinate k σ B) =
    AlgHom.id B (Differ σ B) := by
  apply MvPolynomial.algHom_ext
  intro i
  change diagonalCoordinate k σ B (inverseCoordinate k σ B (MvPolynomial.X i)) = MvPolynomial.X i
  rw [inverseCoordinate, MvPolynomial.aeval_X, diagonalCoordinate_diff]

def coordinateEquiv : Pair k σ B ≃ₐ[B] Differ σ B where
  __ := diagonalCoordinate k σ B
  invFun := inverseCoordinate k σ B
  left_inv := AlgHom.congr_fun (inverse_diagonal k σ B)
  right_inv := AlgHom.congr_fun (diagonal_inverse k σ B)

def evaluationZero : Differ σ B →ₐ[B] B := MvPolynomial.aeval (fun _ : σ => 0)

def variablesIdeal : Ideal (Differ σ B) := Ideal.span (Set.range MvPolynomial.X)

theorem ker_evaluationZero : RingHom.ker (evaluationZero σ B).toRingHom = variablesIdeal σ B := by
  let q := Ideal.Quotient.mkₐ B (variablesIdeal σ B)
  have hX i : q (MvPolynomial.X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have h : q = (Algebra.ofId B _).comp (evaluationZero σ B) := by
    apply MvPolynomial.algHom_ext
    intro i
    change q (MvPolynomial.X i) = algebraMap B _ (MvPolynomial.aeval (fun _ : σ => 0) (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X, map_zero, hX]
  apply le_antisymm
  · intro p hp
    have e : evaluationZero σ B p = 0 := hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [h, AlgHom.comp_apply, e, map_zero]
  · rw [variablesIdeal, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact MvPolynomial.aeval_X _ _


variable [IsScalarTower k (P k σ) B]

theorem evaluation_mixedFold :
    ((evaluationZero σ B).comp (diagonalCoordinate k σ B)).restrictScalars k =
      EtaleTensor.mixedFold k (P k σ) B := by
  have hu : ((evaluationZero σ B).restrictScalars k).comp (lawRight k σ B) =
      (IsScalarTower.toAlgHom k (P k σ) B) := by
    apply MvPolynomial.algHom_ext
    intro i
    change evaluationZero σ B (lawRight k σ B (MvPolynomial.X i)) =
      algebraMap (P k σ) B (MvPolynomial.X i)
    rw [lawRight, MvPolynomial.aeval_X, map_add, evaluationZero, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, add_zero]
    rfl
  apply Algebra.TensorProduct.ext'
  intro a b
  have h : a ⊗ₜ[k] b = lower k σ B a * upper k σ B b := by
    change a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : P k σ)) * ((1 : B) ⊗ₜ[k] b)
    simp [tmul_mul_tmul]
  change evaluationZero σ B (diagonalCoordinate k σ B (a ⊗ₜ[k] b)) = _
  rw [EtaleTensor.mixedFold_tmul, h, map_mul, map_mul, diagonalCoordinate_lower,
    diagonalCoordinate_upper, show evaluationZero σ B (lawRight k σ B b) =
      algebraMap (P k σ) B b from AlgHom.congr_fun hu b, evaluationZero,
    MvPolynomial.aeval_C]
  rfl

theorem coordinate_ideal :
    Ideal.map (diagonalCoordinate k σ B).toRingHom
      (EtaleTensor.pairLeftMixedIdeal k (P k σ) B) = variablesIdeal σ B := by
  have hcomap : Ideal.comap (diagonalCoordinate k σ B).toRingHom (variablesIdeal σ B) =
      EtaleTensor.pairLeftMixedIdeal k (P k σ) B := by
    rw [← ker_evaluationZero, RingHom.comap_ker]
    change RingHom.ker (((evaluationZero σ B).comp
      (diagonalCoordinate k σ B)).restrictScalars k).toRingHom = _
    rw [evaluation_mixedFold, EtaleTensor.pairLeftMixedIdeal_eq_extended,
      EtaleTensor.mixedExtendedIdeal_eq_kernel]
  rw [← hcomap]
  exact Ideal.map_comap_of_surjective _ (coordinateEquiv k σ B).surjective _

def mixedTruncatedCoordinateEquiv (n : ℕ) :
    (Pair k σ B ⧸ (EtaleTensor.pairLeftMixedIdeal k (P k σ) B) ^ (n+1)) ≃+*
      (Differ σ B ⧸ (variablesIdeal σ B) ^ (n+1)) :=
  Ideal.quotientEquiv _ _ (coordinateEquiv k σ B).toRingEquiv (by
    rw [Ideal.map_pow]
    exact congrArg (fun I : Ideal (Differ σ B) => I^(n+1)) (coordinate_ideal k σ B).symm)

theorem mixedTruncatedCoordinate_repr (n : ℕ) (p : Pair k σ B) :
    mixedTruncatedCoordinateEquiv k σ B n (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (diagonalCoordinate k σ B p) := rfl

theorem mixedTruncatedCoordinate_signed (n : ℕ) (i : σ) :
    mixedTruncatedCoordinateEquiv k σ B n (Ideal.Quotient.mk _ (difference k σ B i)) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  rw [mixedTruncatedCoordinate_repr, diagonalCoordinate_diff]

variable [Algebra.FormallyEtale (P k σ) B]

/-- Polynomial coordinates on the actual two-point jet ring of a
formally étale polynomial chart, with coefficients in the chart ring. -/
def etalePairCoordinateEquiv (n : ℕ) :
    ((B ⊗[k] B) ⧸ (KaehlerDifferential.ideal k B) ^ (n+1)) ≃+*
      (Differ σ B ⧸ (variablesIdeal σ B) ^ (n+1)) :=
  (EtaleTensor.leftPairJetRingEquiv k (P k σ) B n).symm.trans
    (mixedTruncatedCoordinateEquiv k σ B n)

theorem etalePairCoordinate_signed (n : ℕ) (i : σ) :
    etalePairCoordinateEquiv k σ B n
      (Ideal.Quotient.mk _ ((1:B) ⊗ₜ[k] (algebraMap (P k σ) B (MvPolynomial.X i)) -
        (algebraMap (P k σ) B (MvPolynomial.X i)) ⊗ₜ[k] (1:B))) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  have e : EtaleTensor.leftPairJetRingEquiv k (P k σ) B n
      (Ideal.Quotient.mk _ (difference k σ B i)) =
      Ideal.Quotient.mk _ ((1:B) ⊗ₜ[k] (algebraMap (P k σ) B (MvPolynomial.X i)) -
        (algebraMap (P k σ) B (MvPolynomial.X i)) ⊗ₜ[k] (1:B)) := by
    change Ideal.Quotient.mk _ (EtaleTensor.replaceSecond k (P k σ) B B
      (difference k σ B i)) = _
    rw [difference, map_sub]
    change Ideal.Quotient.mk _ (EtaleTensor.replaceSecond k (P k σ) B B
      ((1:B) ⊗ₜ[k] (MvPolynomial.X i)) - EtaleTensor.replaceSecond k (P k σ) B B
      ((algebraMap (P k σ) B (MvPolynomial.X i)) ⊗ₜ[k] (1:P k σ))) = _
    rw [EtaleTensor.replaceSecond_tmul, EtaleTensor.replaceSecond_tmul, map_one]
  rw [← e, etalePairCoordinateEquiv, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  exact mixedTruncatedCoordinate_signed k σ B n i

theorem etalePairCoordinate_restrict {m n : ℕ} (h : m ≤ n)
    (z : (B ⊗[k] B) ⧸ (KaehlerDifferential.ideal k B) ^ (n+1)) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))
      (etalePairCoordinateEquiv k σ B n z) =
    etalePairCoordinateEquiv k σ B m
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h)) z) := by
  obtain ⟨v, rfl⟩ := (EtaleTensor.leftPairJetRingEquiv k (P k σ) B n).surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective v
  have e : Ideal.Quotient.factor (Ideal.pow_le_pow_right
      (I := KaehlerDifferential.ideal k B) (Nat.succ_le_succ h))
      (EtaleTensor.leftPairJetRingEquiv k (P k σ) B n (Ideal.Quotient.mk _ x)) =
      EtaleTensor.leftPairJetRingEquiv k (P k σ) B m (Ideal.Quotient.mk _ x) := rfl
  rw [e]
  simp only [etalePairCoordinateEquiv, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    mixedTruncatedCoordinate_repr]
  rfl

open Classical in
/-- The reversed difference reads as minus one in the first-order
coordinate, not as an unsigned generator. -/
theorem etalePairCoordinate_reverse_read (i : σ) :
    CoefficientJet.lowCoeff B σ 2 (Finsupp.single i 1)
      (by simp [Finsupp.degree_single])
      (etalePairCoordinateEquiv k σ B 1
        (-(Ideal.Quotient.mk _ ((1:B) ⊗ₜ[k] (algebraMap (P k σ) B (MvPolynomial.X i)) -
          (algebraMap (P k σ) B (MvPolynomial.X i)) ⊗ₜ[k] (1:B))))) = -1 := by
  rw [map_neg, etalePairCoordinate_signed, map_neg]
  change -(MvPolynomial.coeff (Finsupp.single i 1) (MvPolynomial.X i : MvPolynomial σ B)) = -1
  rw [MvPolynomial.coeff_X]

end
end GLCJet.MixedPairCoordinates
