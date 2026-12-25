import GLCJetMatrixLeadingCancellation

open MvPolynomial GLCJet.TripleCoordinates Matrix
namespace GLCJet.CoefficientJet
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 512

variable (k : Type u) [CommRing k] (σ : Type v)
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

local notation "P" => MvPolynomial σ (A k σ)
local notation "I" => varsIdeal (A k σ) σ
local notation "J" => varsIdeal (A k σ) (σ ⊕ σ)

def faceMatrix (i j : Fin 3) (M : Matrix ι ι P) : Matrix ι ι (D k σ) :=
  fun a b => coordinateFace k σ i j (M a b)

omit [Fintype ι] in
theorem faceMatrix_one (i j : Fin 3) :
    faceMatrix k σ i j (1 : Matrix ι ι P) = 1 := by
  apply Matrix.ext
  intro a b
  by_cases h : a = b <;> simp [faceMatrix, Matrix.one_apply, h]

omit [Fintype ι] [DecidableEq ι] in
theorem faceMatrix_sub (i j : Fin 3) (M N : Matrix ι ι P) :
    faceMatrix k σ i j (M - N) = faceMatrix k σ i j M - faceMatrix k σ i j N := by
  apply Matrix.ext
  intro a b
  exact map_sub (coordinateFace k σ i j) _ _

omit [DecidableEq ι] in
/-- Compare the actual 01–12 product with the actual 02 face
after quotienting by the order-(n+1) diagonal ideal. -/
def matrixFiniteCocycle (n : ℕ) (M : Matrix ι ι P) : Prop :=
  ∀ a b, Ideal.Quotient.mk (J^(n+1)) (faceMatrix k σ 0 2 M a b) =
    Ideal.Quotient.mk _ ((faceMatrix k σ 0 1 M * faceMatrix k σ 1 2 M) a b)

omit [DecidableEq ι] in
theorem matrixFiniteCocycle_restrict (m n : ℕ) (hm : m ≤ n)
    (M : Matrix ι ι P) (hM : matrixFiniteCocycle k σ n M) :
    matrixFiniteCocycle k σ m M := by
  intro a b
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  exact (Ideal.pow_le_pow_right (Nat.succ_le_succ hm))
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (hM a b))

open Classical in
theorem matrix_cocycle_next_unique [Algebra ℚ k] (n : ℕ) (hn : 1 < n)
    (M N : Matrix ι ι P) (hM : matrixFiniteCocycle k σ n M) (hN : matrixFiniteCocycle k σ n N)
    (hM0 : ∀ a b, (M-1) a b ∈ I) (hN0 : ∀ a b, (N-1) a b ∈ I)
    (he : ∀ a b, (M-N) a b ∈ I^n) (a b : ι) :
    (M-N) a b ∈ I^(n+1) := by
  have norm12 : ∀ i j, (faceMatrix k σ 1 2 M - 1) i j ∈ J := by
    intro i j
    rw [← faceMatrix_one k σ 1 2, ← faceMatrix_sub]
    change coordinateFace k σ 1 2 ((M-1) i j) ∈ J
    simpa only [pow_one] using face12_preserves_pow k σ 1 _ (by simpa using hM0 i j)
  have norm01 : ∀ i j, (faceMatrix k σ 0 1 N - 1) i j ∈ J := by
    intro i j
    rw [← faceMatrix_one k σ 0 1, ← faceMatrix_sub]
    change coordinateFace k σ 0 1 ((N-1) i j) ∈ J
    simpa only [pow_one] using face01_preserves_pow k σ 1 _ (by simpa using hN0 i j)
  have d01 : ∀ i j, (faceMatrix k σ 0 1 M - faceMatrix k σ 0 1 N) i j ∈ J^n := by
    intro i j
    rw [← faceMatrix_sub]
    exact face01_preserves_pow k σ n _ (he i j)
  have d12 : ∀ i j, (faceMatrix k σ 1 2 M - faceMatrix k σ 1 2 N) i j ∈ J^n := by
    intro i j
    rw [← faceMatrix_sub]
    exact face12_preserves_pow k σ n _ (he i j)
  have hm := matrix_cocycle_leading_cancellation J n _ _ _ _ norm12 norm01 d01 d12 a b
  let π : D k σ →+* D k σ ⧸ J^(n+1) := Ideal.Quotient.mk _
  have hm' := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hm
  change π ((faceMatrix k σ 0 1 M * faceMatrix k σ 1 2 M -
      faceMatrix k σ 0 1 N * faceMatrix k σ 1 2 N) a b) =
      π (((faceMatrix k σ 0 1 M - faceMatrix k σ 0 1 N) +
        (faceMatrix k σ 1 2 M - faceMatrix k σ 1 2 N)) a b) at hm'
  have hz : π (coordinateFace k σ 0 2 ((M-N) a b)) =
      π (coordinateFace k σ 0 1 ((M-N) a b) + coordinateFace k σ 1 2 ((M-N) a b)) := by
    change π (faceMatrix k σ 0 2 (M-N) a b) =
      π (faceMatrix k σ 0 1 (M-N) a b + faceMatrix k σ 1 2 (M-N) a b)
    have hMa := hM a b
    have hNa := hN a b
    change π (faceMatrix k σ 0 2 M a b) = π ((faceMatrix k σ 0 1 M * faceMatrix k σ 1 2 M) a b) at hMa
    change π (faceMatrix k σ 0 2 N a b) = π ((faceMatrix k σ 0 1 N * faceMatrix k σ 1 2 N) a b) at hNa
    rw [faceMatrix_sub, faceMatrix_sub, faceMatrix_sub, Matrix.sub_apply, map_sub, hMa, hNa, ← map_sub]
    exact hm'
  let δ := (M-N) a b
  let c := homogeneousComponent n δ
  have e : δ-c ∈ I^(n+1) := homogeneous_mod_high k σ n δ (he a b)
  have E01 : π (coordinateFace k σ 0 1 δ) = π (coordinateFace k σ 0 1 c) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [← map_sub]
    exact face01_preserves_pow k σ _ _ e
  have E12 : π (coordinateFace k σ 1 2 δ) = π (coordinateFace k σ 1 2 c) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [← map_sub]
    exact face12_preserves_pow k σ _ _ e
  have E02 : π (coordinateFace k σ 0 2 δ) = π (coordinateFace k σ 0 2 c) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [← map_sub]
    exact face02_preserves_pow k σ _ _ e
  change π (coordinateFace k σ 0 2 δ) =
    π (coordinateFace k σ 0 1 δ + coordinateFace k σ 1 2 δ) at hz
  rw [map_add, E02, E01, E12, ← map_add] at hz
  have hc : c = 0 := leading_face_additive_zero k σ n hn c (homogeneousComponent_isHomogeneous _ _) hz
  rwa [hc, sub_zero] at e

/-- Normalized matrix-valued cocycles in a framed polynomial chart are
determined at every finite order by their actual first jet. -/
theorem finite_matrix_cocycle_unique [Algebra ℚ k] (n : ℕ)
    (M N : Matrix ι ι P) (hM : matrixFiniteCocycle k σ n M) (hN : matrixFiniteCocycle k σ n N)
    (hM0 : ∀ a b, (M-1) a b ∈ I) (hN0 : ∀ a b, (N-1) a b ∈ I)
    (he : ∀ a b, (M-N) a b ∈ I^2) (a b : ι) :
    Ideal.Quotient.mk (I^(n+1)) (M a b) = Ideal.Quotient.mk _ (N a b) := by
  have all : ∀ a b, (M-N) a b ∈ I^(n+1) := by
    induction n with
    | zero => exact fun a b => (Ideal.pow_le_pow_right (show 0+1 ≤ 2 by decide)) (he a b)
    | succ n ih =>
      cases n with
      | zero => exact he
      | succ n =>
        apply matrix_cocycle_next_unique k σ _ (by omega) M N hM hN hM0 hN0
        exact ih (matrixFiniteCocycle_restrict k σ _ _ (Nat.le_succ _) M hM)
          (matrixFiniteCocycle_restrict k σ _ _ (Nat.le_succ _) N hN)
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (all a b)

end
end GLCJet.CoefficientJet
