import GLCJetMatrixCocycleUniqueness
import GLCPolynomialJetTruncation

open MvPolynomial GLCJet.TripleCoordinates Matrix
open scoped GLCJet.TripleCoordinates
namespace GLCJet.CoefficientJet
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 512

variable (k : Type u) [CommRing k] (σ : Type v)
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

local notation "P" => MvPolynomial σ (A k σ)

abbrev ActualPairJet (n : ℕ) :=
  GLCJet.PolyCoordinates.Pair k σ ⧸ GLCJet.PolyCoordinates.I k σ ^ (n+1)

def representInPair (n : ℕ) (p : P) : ActualPairJet k σ n :=
  Ideal.Quotient.mk _ (GLCJet.PolyCoordinates.inverseCoordinate k σ p)

theorem representInPair_coordinate (n : ℕ) (p : P) :
    GLCJet.PolyCoordinates.truncatedCoordinateEquiv k σ n (representInPair k σ n p) =
      Ideal.Quotient.mk _ p := by
  rw [representInPair, GLCJet.PolyCoordinates.truncatedCoordinate_repr]
  congr 1
  exact (GLCJet.PolyCoordinates.coordinateEquiv k σ).apply_symm_apply p

theorem representInPair_surjective (n : ℕ) :
    Function.Surjective (representInPair k σ n) := by
  intro x
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective
    (GLCJet.PolyCoordinates.truncatedCoordinateEquiv k σ n x)
  exact ⟨p, (GLCJet.PolyCoordinates.truncatedCoordinateEquiv k σ n).injective
    ((representInPair_coordinate k σ n p).trans hp)⟩

theorem representInPair_edge (n : ℕ) (i j : Fin 3) (p : P) :
    jetEquiv k σ n
      (GLCJet.TripleChart.edgeJet k (A k σ) n i j (representInPair k σ n p)) =
    Ideal.Quotient.mk _ (coordinateFace k σ i j p) := rfl

/-- The degree-n cocycle as a statement in the actual tensor quotients,
rather than on particular polynomial representatives. -/
def actualMatrixCocycle (n : ℕ) (M : Matrix ι ι (ActualPairJet k σ n)) : Prop :=
  ((GLCJet.TripleChart.edgeJet k (A k σ) n 0 1).toRingHom.mapMatrix M) *
    ((GLCJet.TripleChart.edgeJet k (A k σ) n 1 2).toRingHom.mapMatrix M) =
      (GLCJet.TripleChart.edgeJet k (A k σ) n 0 2).toRingHom.mapMatrix M

theorem coordinate_cocycle_iff_actual (n : ℕ) (M : Matrix ι ι P) :
    matrixFiniteCocycle k σ n M ↔ actualMatrixCocycle k σ n (M.map (representInPair k σ n)) := by
  let E := (jetEquiv k σ n).toRingHom.mapMatrix (m := ι)
  have comp (i j : Fin 3) :
      E ((GLCJet.TripleChart.edgeJet k (A k σ) n i j).toRingHom.mapMatrix
        (M.map (representInPair k σ n))) =
      (Ideal.Quotient.mk (variableIdeal k σ^(n+1))).mapMatrix (faceMatrix k σ i j M) := by
    apply Matrix.ext
    intro a b
    exact representInPair_edge k σ n i j (M a b)
  constructor
  · intro H
    unfold actualMatrixCocycle
    have hE : Function.Injective E := by
      intro V W h
      apply Matrix.ext
      intro a b
      exact (jetEquiv k σ n).injective
        (congrArg (fun Z : Matrix ι ι (DJ k σ n) => Z a b) h)
    apply hE
    rw [map_mul, comp, comp, comp, ← map_mul]
    apply Matrix.ext
    intro a b
    exact (H a b).symm
  · intro H a b
    have h := congrArg E H
    rw [map_mul, comp, comp, comp, ← map_mul] at h
    exact (congrArg (fun N => N a b) h).symm

theorem coordinate_cocycle_of_actual (n : ℕ) (M : Matrix ι ι P)
    (hM : actualMatrixCocycle k σ n (M.map (representInPair k σ n))) :
    matrixFiniteCocycle k σ n M :=
  (coordinate_cocycle_iff_actual k σ n M).mpr hM

omit [Fintype ι] [DecidableEq ι] in
theorem representInPair_restrict {m n : ℕ} (h : m ≤ n) (p : P) :
    GLCJet.PolyCoordinates.jetRestrict k σ h (representInPair k σ n p) =
      representInPair k σ m p := rfl

/-- Equality of actual first jets determines any normalized finite
matrix cocycle on a framed polynomial chart over a rational algebra. -/
theorem actual_matrix_cocycle_first_jet_unique [Algebra ℚ k]
    (n : ℕ) (hn : 1 ≤ n) (M N : Matrix ι ι (ActualPairJet k σ n))
    (hM : actualMatrixCocycle k σ n M) (hN : actualMatrixCocycle k σ n N)
    (hM0 : (GLCJet.PolyCoordinates.jetRestrict k σ (Nat.zero_le n)).mapMatrix M = 1)
    (hN0 : (GLCJet.PolyCoordinates.jetRestrict k σ (Nat.zero_le n)).mapMatrix N = 1)
    (he : (GLCJet.PolyCoordinates.jetRestrict k σ hn).mapMatrix M =
      (GLCJet.PolyCoordinates.jetRestrict k σ hn).mapMatrix N) :
    M = N := by
  classical
  choose p hp using fun a b => representInPair_surjective k σ n (M a b)
  choose q hq using fun a b => representInPair_surjective k σ n (N a b)
  have Mp : Matrix.map p (representInPair k σ n) = M := Matrix.ext hp
  have Nq : Matrix.map q (representInPair k σ n) = N := Matrix.ext hq
  have Hp := coordinate_cocycle_of_actual k σ n p (by rw [Mp]; exact hM)
  have Hq := coordinate_cocycle_of_actual k σ n q (by rw [Nq]; exact hN)
  have normal (D : Matrix ι ι (ActualPairJet k σ n)) (d : Matrix ι ι P)
      (hd : ∀ a b, representInPair k σ n (d a b) = D a b)
      (hD0 : (GLCJet.PolyCoordinates.jetRestrict k σ (Nat.zero_le n)).mapMatrix D = 1) :
      ∀ a b, (d-1) a b ∈ varsIdeal (A k σ) σ := by
    intro a b
    have e := congrArg (fun Z : Matrix ι ι (ActualPairJet k σ 0) => Z a b) hD0
    change GLCJet.PolyCoordinates.jetRestrict k σ (Nat.zero_le n) (D a b) = _ at e
    rw [← hd a b, representInPair_restrict] at e
    have eo := congrArg (GLCJet.PolyCoordinates.truncatedCoordinateEquiv k σ 0) e
    rw [representInPair_coordinate] at eo
    have er : GLCJet.PolyCoordinates.truncatedCoordinateEquiv k σ 0
        ((1 : Matrix ι ι (ActualPairJet k σ 0)) a b) =
        Ideal.Quotient.mk _ ((1 : Matrix ι ι P) a b) := by
      by_cases c : a=b <;> simp [Matrix.one_apply,c]
    rw [er] at eo
    have e2 := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp eo
    simpa only [Matrix.sub_apply, Nat.zero_add, pow_one] using e2
  have He : ∀ a b, ((p : Matrix ι ι P)-q) a b ∈ varsIdeal (A k σ) σ ^ 2 := by
    intro a b
    have e := congrArg (fun D : Matrix ι ι (ActualPairJet k σ 1) => D a b) he
    change GLCJet.PolyCoordinates.jetRestrict k σ hn (M a b) =
      GLCJet.PolyCoordinates.jetRestrict k σ hn (N a b) at e
    rw [← hp a b, ← hq a b, representInPair_restrict, representInPair_restrict] at e
    have eo := congrArg (GLCJet.PolyCoordinates.truncatedCoordinateEquiv k σ 1) e
    rw [representInPair_coordinate, representInPair_coordinate] at eo
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp eo
  apply Matrix.ext
  intro a b
  rw [← hp a b, ← hq a b]
  apply (GLCJet.PolyCoordinates.truncatedCoordinateEquiv k σ n).injective
  rw [representInPair_coordinate, representInPair_coordinate]
  exact finite_matrix_cocycle_unique k σ n p q Hp Hq (normal M p hp hM0)
    (normal N q hq hN0) He a b

end
end GLCJet.CoefficientJet
