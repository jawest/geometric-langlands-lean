import GLCMixedTriplePolynomialCoordinates

open Algebra TensorProduct MvPolynomial
namespace GLCJet.EtalePolynomialFaces
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 3000000
set_option maxRecDepth 2400

variable (k : Type u) [CommRing k] (σ : Type u)
abbrev P := MvPolynomial σ k
variable (B : Type u) [CommRing B] [Algebra k B] [Algebra (P k σ) B]
variable [IsScalarTower k (P k σ) B] [Algebra.FormallyEtale (P k σ) B]

open SecondDiagonal
open MixedPairCoordinates (etalePairCoordinateEquiv etalePairCoordinate_signed)
open MixedTripleCoordinates (etaleTripleCoordinateEquiv etaleTripleCoordinate_replace)

def edgeCoordinate (n : ℕ) (i j : Fin 3) :
    (MvPolynomial σ B ⧸ (MixedPairCoordinates.variablesIdeal σ B)^(n+1)) →+*
      (MvPolynomial (σ ⊕ σ) B ⧸ (MixedTripleCoordinates.variablesIdeal σ B)^(n+1)) :=
  (etaleTripleCoordinateEquiv k σ B n).toRingHom.comp
    ((TripleChart.edgeJet k B n i j).toRingHom.comp
      (etalePairCoordinateEquiv k σ B n).symm.toRingHom)

theorem differ_on_edge (n : ℕ) (i j : Fin 3) (r : σ) :
    let a := algebraMap (P k σ) B (X r)
    edgeCoordinate k σ B n i j (Ideal.Quotient.mk _ (X r)) =
      etaleTripleCoordinateEquiv k σ B n
        (Ideal.Quotient.mk _ (TripleChart.pointAt k B j a - TripleChart.pointAt k B i a)) := by
  dsimp only
  let a := algebraMap (P k σ) B (X r)
  change etaleTripleCoordinateEquiv k σ B n
    (TripleChart.edgeJet k B n i j
      ((etalePairCoordinateEquiv k σ B n).symm (Ideal.Quotient.mk _ (X r)))) = _
  rw [← etalePairCoordinate_signed k σ B n r, RingEquiv.symm_apply_apply, map_sub]
  have e : TripleChart.edgeJet k B n i j
      (LocalChart.right k B n a - LocalChart.left k B n a) =
      Ideal.Quotient.mk _ (TripleChart.pointAt k B j a - TripleChart.pointAt k B i a) := by
    rw [map_sub, TripleChart.edgeJet_right, TripleChart.edgeJet_left, map_sub]
    rfl
  -- Use the actual left/right quotient representatives, rather than
  -- reducing the chart coefficients to the first endpoint.
  exact congrArg (etaleTripleCoordinateEquiv k σ B n) (by
    simpa only [map_sub] using e)

theorem zero_endpoint_pair_coordinate (n : ℕ) (b : B) :
    etalePairCoordinateEquiv k σ B n (LocalChart.left k B n b) =
      Ideal.Quotient.mk _ (C b) := by
  let p : B ⊗[k] (P k σ) := b ⊗ₜ[k] 1
  have h : EtaleTensor.leftPairJetRingEquiv k (P k σ) B n
      (Ideal.Quotient.mk _ p) = LocalChart.left k B n b := by
    change Ideal.Quotient.mk _ (EtaleTensor.replaceSecond k (P k σ) B B p) =
      Ideal.Quotient.mk _ (b ⊗ₜ[k] (1:B))
    rw [show p = b ⊗ₜ[k] (1:P k σ) from rfl, EtaleTensor.replaceSecond_tmul, map_one]
  rw [← h, etalePairCoordinateEquiv, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    MixedPairCoordinates.mixedTruncatedCoordinate_repr]
  exact congrArg (Ideal.Quotient.mk _) (MixedPairCoordinates.diagonalCoordinate_lower k σ B b)

theorem constant_on_edge (n : ℕ) (i j : Fin 3) (b : B) :
    edgeCoordinate k σ B n i j (Ideal.Quotient.mk _ (C b)) =
      etaleTripleCoordinateEquiv k σ B n
        (Ideal.Quotient.mk _ (TripleChart.pointAt k B i b)) := by
  change etaleTripleCoordinateEquiv k σ B n
    (TripleChart.edgeJet k B n i j
      ((etalePairCoordinateEquiv k σ B n).symm (Ideal.Quotient.mk _ (C b)))) = _
  rw [← zero_endpoint_pair_coordinate k σ B n b, RingEquiv.symm_apply_apply, TripleChart.edgeJet_left]
  rfl


theorem step_on_01 (n : ℕ) (r : σ) :
    edgeCoordinate k σ B n 0 1 (Ideal.Quotient.mk _ (X r)) =
      Ideal.Quotient.mk _ (X (Sum.inl r)) := by
  rw [differ_on_edge]
  exact MixedTripleCoordinates.etaleTripleCoordinate_step01 k σ B n r

theorem step_on_12 (n : ℕ) (r : σ) :
    edgeCoordinate k σ B n 1 2 (Ideal.Quotient.mk _ (X r)) =
      Ideal.Quotient.mk _ (X (Sum.inr r)) := by
  rw [differ_on_edge]
  exact MixedTripleCoordinates.etaleTripleCoordinate_step12 k σ B n r

theorem step_on_02 (n : ℕ) (r : σ) :
    edgeCoordinate k σ B n 0 2 (Ideal.Quotient.mk _ (X r)) =
      Ideal.Quotient.mk _ (X (Sum.inl r) + X (Sum.inr r)) := by
  rw [differ_on_edge]
  let a := algebraMap (P k σ) B (X r)
  change etaleTripleCoordinateEquiv k σ B n
    (Ideal.Quotient.mk _ (point2 k B a - point0 k B a)) = _
  have h : point2 k B a - point0 k B a =
      (point1 k B a - point0 k B a) + (point2 k B a - point1 k B a) := by abel
  rw [h, map_add, map_add, MixedTripleCoordinates.etaleTripleCoordinate_step01,
    MixedTripleCoordinates.etaleTripleCoordinate_step12, map_add]

theorem zero_endpoint_triple_coordinate (n : ℕ) (b : B) :
    etaleTripleCoordinateEquiv k σ B n (Ideal.Quotient.mk _ (SecondDiagonal.point0 k B b)) =
      Ideal.Quotient.mk _ (C b) := by
  let p : B ⊗[k] (P k σ ⊗[k] P k σ) := b ⊗ₜ[k] (1 ⊗ₜ[k] 1)
  have h : EtaleTensor.replaceAwayFromLeft k (P k σ) B p = SecondDiagonal.point0 k B b := by
    change EtaleTensor.replaceAwayFromLeft k (P k σ) B
      (b ⊗ₜ[k] ((1:P k σ) ⊗ₜ[k] (1:P k σ))) = _
    rw [EtaleTensor.replaceAwayFromLeft_tmul, map_one]
    rfl
  rw [← h, etaleTripleCoordinate_replace]
  exact congrArg (Ideal.Quotient.mk _) (MixedTripleCoordinates.eval_point0 k σ B b)

theorem constant_on_01 (n : ℕ) (b : B) :
    edgeCoordinate k σ B n 0 1 (Ideal.Quotient.mk _ (C b)) = Ideal.Quotient.mk _ (C b) := by
  rw [constant_on_edge]
  exact zero_endpoint_triple_coordinate k σ B n b

theorem constant_on_02 (n : ℕ) (b : B) :
    edgeCoordinate k σ B n 0 2 (Ideal.Quotient.mk _ (C b)) = Ideal.Quotient.mk _ (C b) := by
  rw [constant_on_edge]
  exact zero_endpoint_triple_coordinate k σ B n b


def coordinateAugmentation (n : ℕ) :
    (MvPolynomial (σ ⊕ σ) B ⧸ (MixedTripleCoordinates.variablesIdeal σ B)^(n+1)) →+* B :=
  Ideal.Quotient.lift _ (MixedPairCoordinates.evaluationZero (σ ⊕ σ) B).toRingHom (by
    intro p hp
    have h := Ideal.pow_le_self (Nat.succ_ne_zero n) hp
    change p ∈ MixedPairCoordinates.variablesIdeal (σ ⊕ σ) B at h
    rw [← MixedPairCoordinates.ker_evaluationZero] at h
    exact h)

theorem coordinateAugmentation_actual (n : ℕ)
    (z : Three k B ⧸ (totalIdeal k B)^(n+1)) :
    coordinateAugmentation σ B n (etaleTripleCoordinateEquiv k σ B n z) =
      (Ideal.Quotient.lift _ (collapse k B).toRingHom
        (fun _ h => Ideal.pow_le_self (Nat.succ_ne_zero n) h)) z := by
  obtain ⟨v,rfl⟩ := (EtaleTensor.leftTripleJetRingEquiv k (P k σ) B n).surjective z
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective v
  change coordinateAugmentation σ B n
    (etaleTripleCoordinateEquiv k σ B n
      (Ideal.Quotient.mk _ (EtaleTensor.replaceAwayFromLeft k (P k σ) B w))) = _
  rw [etaleTripleCoordinate_replace]
  change MixedPairCoordinates.evaluationZero (σ ⊕ σ) B
    (MixedTripleCoordinates.coordinates k σ B w) =
      collapse k B (EtaleTensor.replaceAwayFromLeft k (P k σ) B w)
  exact AlgHom.congr_fun (MixedTripleCoordinates.evaluation_mixedFold k σ B) w

theorem middle_coefficient_augmentation (n : ℕ) (b : B) :
    coordinateAugmentation σ B n (edgeCoordinate k σ B n 1 2 (Ideal.Quotient.mk _ (C b))) =
      coordinateAugmentation σ B n (Ideal.Quotient.mk _ (C b)) := by
  rw [constant_on_edge, coordinateAugmentation_actual]
  change collapse k B (point1 k B b) = MixedPairCoordinates.evaluationZero (σ ⊕ σ) B (C b)
  rw [collapse_point1]
  rw [MixedPairCoordinates.evaluationZero, MvPolynomial.aeval_C]
  rfl


/-- A base polynomial generator read at the middle includes the full
first step. In particular the coefficient homomorphism on 12 is
not the coefficient inclusion at point zero. -/
theorem base_generator_on_12 (n : ℕ) (i : σ) :
    let a := algebraMap (P k σ) B (X i)
    edgeCoordinate k σ B n 1 2 (Ideal.Quotient.mk _ (C a)) =
      Ideal.Quotient.mk _ (C a + X (Sum.inl i)) := by
  dsimp only
  rw [constant_on_edge]
  let p := MixedTripleCoordinates.p1 k σ B (X i)
  have h : EtaleTensor.replaceAwayFromLeft k (P k σ) B p =
      point1 k B (algebraMap (P k σ) B (X i)) := by
    change EtaleTensor.replaceAwayFromLeft k (P k σ) B
      ((1 : B) ⊗ₜ[k] (X i ⊗ₜ[k] (1 : P k σ))) = _
    rw [EtaleTensor.replaceAwayFromLeft_tmul, map_one]
    rfl
  change etaleTripleCoordinateEquiv k σ B n
    (Ideal.Quotient.mk _ (point1 k B (algebraMap (P k σ) B (X i)))) = _
  rw [← h, etaleTripleCoordinate_replace]
  change Ideal.Quotient.mk _ (MixedTripleCoordinates.coordinates k σ B
    (MixedTripleCoordinates.p1 k σ B (X i))) = _
  rw [MixedTripleCoordinates.eval_point1, MixedTripleCoordinates.right1, MvPolynomial.aeval_X]

open Classical in
/-- The first direction reads one on the genuine second short face,
and zero if its coefficient is incorrectly frozen at point zero. -/
theorem middle_coefficient_signed_control (i : σ) :
    let a := algebraMap (P k σ) B (X i)
    let d := Finsupp.single (Sum.inl i : σ ⊕ σ) 1
    CoefficientJet.lowCoeff B (σ ⊕ σ) 2 d (by simp [d, Finsupp.degree_single])
      (edgeCoordinate k σ B 1 1 2 (Ideal.Quotient.mk _ (C a))) = 1 ∧
    CoefficientJet.lowCoeff B (σ ⊕ σ) 2 d (by simp [d, Finsupp.degree_single])
      (Ideal.Quotient.mk _ (C a)) = 0 := by
  dsimp only
  rw [base_generator_on_12]
  let a := algebraMap (P k σ) B (X i)
  let d := Finsupp.single (Sum.inl i : σ ⊕ σ) 1
  change MvPolynomial.coeff d (C a + X (Sum.inl i)) = 1 ∧
    MvPolynomial.coeff d (C a : MvPolynomial (σ ⊕ σ) B) = 0
  have h : d ≠ 0 := by
    intro e
    have e' := congrArg (fun f : (σ ⊕ σ) →₀ ℕ => f (Sum.inl i)) e
    simp [d] at e'
  simp [MvPolynomial.coeff_C, MvPolynomial.coeff_X, h, Ne.symm h, d]

end
end GLCJet.EtalePolynomialFaces
