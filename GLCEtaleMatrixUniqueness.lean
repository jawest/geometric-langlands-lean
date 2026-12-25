import GLCEtaleMatrixLeading

open Algebra TensorProduct MvPolynomial Matrix
namespace GLCJet.EtalePolynomialFaces
noncomputable section
universe u w
set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 4000000
set_option maxRecDepth 2400

open SecondDiagonal
variable (k : Type u) [CommRing k] (σ : Type u)
variable (B : Type u) [CommRing B] [Algebra k B] [Algebra (P k σ) B]
variable [IsScalarTower k (P k σ) B] [Algebra.FormallyEtale (P k σ) B]
local notation "I" => MixedPairCoordinates.variablesIdeal σ B
local notation "J" => MixedTripleCoordinates.variablesIdeal σ B

def coordinateTripleRestrict {m n : ℕ} (h : m ≤ n) :
    triplePolyJet σ B n →+* triplePolyJet σ B m :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

def actualTripleRestrict {m n : ℕ} (h : m ≤ n) :
    (Three k B ⧸ (totalIdeal k B)^(n+1)) →+*
      (Three k B ⧸ (totalIdeal k B)^(m+1)) :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

theorem triple_coordinate_restrict {m n : ℕ} (h : m ≤ n)
    (z : Three k B ⧸ (totalIdeal k B)^(n+1)) :
    coordinateTripleRestrict σ B h (MixedTripleCoordinates.etaleTripleCoordinateEquiv k σ B n z) =
      MixedTripleCoordinates.etaleTripleCoordinateEquiv k σ B m (actualTripleRestrict k B h z) := by
  obtain ⟨v,rfl⟩ := (EtaleTensor.leftTripleJetRingEquiv k (P k σ) B n).surjective z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective v
  change coordinateTripleRestrict σ B h (MixedTripleCoordinates.etaleTripleCoordinateEquiv k σ B n
    (Ideal.Quotient.mk _ (EtaleTensor.replaceAwayFromLeft k (P k σ) B x))) =
    MixedTripleCoordinates.etaleTripleCoordinateEquiv k σ B m
      (Ideal.Quotient.mk _ (EtaleTensor.replaceAwayFromLeft k (P k σ) B x))
  rw [MixedTripleCoordinates.etaleTripleCoordinate_replace,
    MixedTripleCoordinates.etaleTripleCoordinate_replace]
  rfl

theorem actualEdge_restrict {m n : ℕ} (h : m ≤ n) (i j : Fin 3)
    (z : LocalChart.Jets k B n) :
    actualTripleRestrict k B h (TripleChart.edgeJet k B n i j z) =
      TripleChart.edgeJet k B m i j
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h)) z) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem facePolynomial_restrict {m n : ℕ} (h : m ≤ n) (i j : Fin 3) (p : MvPolynomial σ B) :
    coordinateTripleRestrict σ B h (facePolynomial k σ B n i j p) =
      facePolynomial k σ B m i j p := by
  let z := (MixedPairCoordinates.etalePairCoordinateEquiv k σ B n).symm (Ideal.Quotient.mk _ p)
  change coordinateTripleRestrict σ B h
      (MixedTripleCoordinates.etaleTripleCoordinateEquiv k σ B n
        (TripleChart.edgeJet k B n i j z)) =
    MixedTripleCoordinates.etaleTripleCoordinateEquiv k σ B m (TripleChart.edgeJet k B m i j
      ((MixedPairCoordinates.etalePairCoordinateEquiv k σ B m).symm (Ideal.Quotient.mk _ p)))
  rw [triple_coordinate_restrict, actualEdge_restrict]
  congr 2

variable {ι : Type w} [Fintype ι] [DecidableEq ι]

theorem etaleMatrixCocycle_restrict {m n : ℕ} (h : m ≤ n)
    (M : Matrix ι ι (MvPolynomial σ B)) (H : etaleMatrixCocycle k σ B n M) :
    etaleMatrixCocycle k σ B m M := by
  let f := (coordinateTripleRestrict σ B h).mapMatrix (m := ι)
  have e (i j : Fin 3) : f ((facePolynomial k σ B n i j).mapMatrix M) =
      (facePolynomial k σ B m i j).mapMatrix M := by
    ext a b
    exact facePolynomial_restrict k σ B h i j (M a b)
  have z := congrArg f H
  rw [map_mul, e, e, e] at z
  exact z

theorem etale_matrix_cocycle_unique [Algebra ℚ B] (n : ℕ)
    (M N : Matrix ι ι (MvPolynomial σ B))
    (HM : etaleMatrixCocycle k σ B n M) (HN : etaleMatrixCocycle k σ B n N)
    (M0 : ∀ a b, (M-1) a b ∈ I) (N0 : ∀ a b, (N-1) a b ∈ I)
    (H : ∀ a b, (M-N) a b ∈ I^2) (a b : ι) :
    Ideal.Quotient.mk (I^(n+1)) (M a b) = Ideal.Quotient.mk _ (N a b) := by
  have all : ∀ a b, (M-N) a b ∈ I^(n+1) := by
    induction n with
    | zero => exact fun a b => (Ideal.pow_le_pow_right (show 0+1 ≤ 2 by decide)) (H a b)
    | succ n ih =>
      cases n with
      | zero => exact H
      | succ n =>
        apply etale_matrix_cocycle_next k σ B _ (by omega) M N HM HN M0 N0
        exact ih (etaleMatrixCocycle_restrict k σ B (Nat.le_succ _) M HM)
          (etaleMatrixCocycle_restrict k σ B (Nat.le_succ _) N HN)
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (all a b)


abbrev actualPair (n : ℕ) :=
  (B ⊗[k] B) ⧸ (KaehlerDifferential.ideal k B)^(n+1)

def actualPairRestrict {m n : ℕ} (h : m ≤ n) :
    actualPair k B n →+* actualPair k B m :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

def actualCocycle (n : ℕ) (M : Matrix ι ι (actualPair k B n)) : Prop :=
  (TripleChart.edgeJet k B n 0 1).toRingHom.mapMatrix M *
    (TripleChart.edgeJet k B n 1 2).toRingHom.mapMatrix M =
    (TripleChart.edgeJet k B n 0 2).toRingHom.mapMatrix M

def fromPolynomial (n : ℕ) (p : MvPolynomial σ B) : actualPair k B n :=
  (MixedPairCoordinates.etalePairCoordinateEquiv k σ B n).symm (Ideal.Quotient.mk _ p)

theorem polynomial_surjective (n : ℕ) :
    Function.Surjective (fromPolynomial k σ B n) := by
  intro z
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective
    ((MixedPairCoordinates.etalePairCoordinateEquiv k σ B n) z)
  exact ⟨p, by rw [fromPolynomial, hp, RingEquiv.symm_apply_apply]⟩

theorem fromPolynomial_restrict {m n : ℕ} (h : m ≤ n) (p : MvPolynomial σ B) :
    actualPairRestrict k B h (fromPolynomial k σ B n p) = fromPolynomial k σ B m p := by
  apply (MixedPairCoordinates.etalePairCoordinateEquiv k σ B m).injective
  change MixedPairCoordinates.etalePairCoordinateEquiv k σ B m
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))
      ((MixedPairCoordinates.etalePairCoordinateEquiv k σ B n).symm (Ideal.Quotient.mk _ p))) =
      (MixedPairCoordinates.etalePairCoordinateEquiv k σ B m)
        ((MixedPairCoordinates.etalePairCoordinateEquiv k σ B m).symm (Ideal.Quotient.mk _ p))
  rw [← MixedPairCoordinates.etalePairCoordinate_restrict k σ B h, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]
  rfl

theorem coordinateCocycle_of_actual (n : ℕ) (M : Matrix ι ι (MvPolynomial σ B))
    (h : actualCocycle k B n (M.map (fromPolynomial k σ B n))) :
    etaleMatrixCocycle k σ B n M := by
  let f := (MixedTripleCoordinates.etaleTripleCoordinateEquiv k σ B n).toRingHom.mapMatrix (m := ι)
  have e (i j : Fin 3) : f ((TripleChart.edgeJet k B n i j).toRingHom.mapMatrix
      (M.map (fromPolynomial k σ B n))) = (facePolynomial k σ B n i j).mapMatrix M := by
    ext a b
    rfl
  have z := congrArg f h
  rw [map_mul, e, e, e] at z
  exact z

include σ in
/-- Conditional finite-order uniqueness for existing normalized matrix
cocycles on a formally étale chart. This does not assert existence. -/
theorem actual_etale_cocycle_first_jet_unique [Algebra ℚ B] (n : ℕ) (hn : 1 ≤ n)
    (M N : Matrix ι ι (actualPair k B n))
    (HM : actualCocycle k B n M) (HN : actualCocycle k B n N)
    (M0 : (actualPairRestrict k B (Nat.zero_le n)).mapMatrix M = 1)
    (N0 : (actualPairRestrict k B (Nat.zero_le n)).mapMatrix N = 1)
    (H : (actualPairRestrict k B hn).mapMatrix M = (actualPairRestrict k B hn).mapMatrix N) :
    M = N := by
  classical
  choose p hp using fun a b => polynomial_surjective k σ B n (M a b)
  choose q hq using fun a b => polynomial_surjective k σ B n (N a b)
  have Mp : Matrix.map p (fromPolynomial k σ B n) = M := Matrix.ext hp
  have Nq : Matrix.map q (fromPolynomial k σ B n) = N := Matrix.ext hq
  have Hp := coordinateCocycle_of_actual k σ B n p (by rw [Mp]; exact HM)
  have Hq := coordinateCocycle_of_actual k σ B n q (by rw [Nq]; exact HN)
  have normal (D : Matrix ι ι (actualPair k B n)) (d : Matrix ι ι (MvPolynomial σ B))
      (hd : ∀ a b, fromPolynomial k σ B n (d a b) = D a b)
      (hD0 : (actualPairRestrict k B (Nat.zero_le n)).mapMatrix D = 1) :
      ∀ a b, (d-1) a b ∈ I := by
    intro a b
    have e := congrArg (fun Z : Matrix ι ι (actualPair k B 0) => Z a b) hD0
    change actualPairRestrict k B (Nat.zero_le n) (D a b) = _ at e
    rw [← hd a b, fromPolynomial_restrict] at e
    have eo := congrArg (MixedPairCoordinates.etalePairCoordinateEquiv k σ B 0) e
    change (MixedPairCoordinates.etalePairCoordinateEquiv k σ B 0)
      ((MixedPairCoordinates.etalePairCoordinateEquiv k σ B 0).symm (Ideal.Quotient.mk _ (d a b))) =
      (MixedPairCoordinates.etalePairCoordinateEquiv k σ B 0) ((1 : Matrix ι ι (actualPair k B 0)) a b) at eo
    rw [RingEquiv.apply_symm_apply] at eo
    have er : MixedPairCoordinates.etalePairCoordinateEquiv k σ B 0
        ((1 : Matrix ι ι (actualPair k B 0)) a b) =
        Ideal.Quotient.mk _ ((1 : Matrix ι ι (MvPolynomial σ B)) a b) := by
      by_cases c : a=b <;> simp [Matrix.one_apply,c]
    rw [er] at eo
    have e2 := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp eo
    simpa only [Matrix.sub_apply, Nat.zero_add, pow_one] using e2
  have He : ∀ a b, ((p : Matrix ι ι (MvPolynomial σ B))-q) a b ∈ I^2 := by
    intro a b
    have e := congrArg (fun D : Matrix ι ι (actualPair k B 1) => D a b) H
    change actualPairRestrict k B hn (M a b) = actualPairRestrict k B hn (N a b) at e
    rw [← hp a b, ← hq a b, fromPolynomial_restrict, fromPolynomial_restrict] at e
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
      ((MixedPairCoordinates.etalePairCoordinateEquiv k σ B 1).symm.injective e)
  apply Matrix.ext
  intro a b
  rw [← hp a b, ← hq a b]
  exact congrArg (MixedPairCoordinates.etalePairCoordinateEquiv k σ B n).symm
    (etale_matrix_cocycle_unique k σ B n p q Hp Hq (normal M p hp M0) (normal N q hq N0) He a b)

end
end GLCJet.EtalePolynomialFaces
