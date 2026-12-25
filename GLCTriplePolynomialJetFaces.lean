import GLCTriplePolynomialJetCoordinates
import GLCTripleJetsLocalFaces
import GLCSecondJetsMixedTest
import GLCSecondJetsFaces

open Algebra TensorProduct MvPolynomial
open GLCJet.SecondDiagonal
namespace GLCJet.TripleCoordinates
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2400

variable (k : Type u) [CommRing k] (σ : Type v)

def pairDiff (a : A k σ) : Two k (A k σ) := SecondDiagonal.difference k (A k σ) a

theorem edge_diff (i j : Fin 3) (a : A k σ) :
    TripleChart.edge k (A k σ) i j (pairDiff k σ a) =
      TripleChart.pointAt k (A k σ) j a - TripleChart.pointAt k (A k σ) i a :=
  difference_face k (A k σ) _ _ a

theorem edge01_signed (i : σ) :
    coordinates k σ (TripleChart.edge k (A k σ) 0 1 (pairDiff k σ (X i))) =
      X (Sum.inl i) := by
  rw [edge_diff]
  exact coord_step01 k σ i

theorem edge12_signed (i : σ) :
    coordinates k σ (TripleChart.edge k (A k σ) 1 2 (pairDiff k σ (X i))) =
      X (Sum.inr i) := by
  rw [edge_diff]
  exact coord_step12 k σ i

theorem edge02_signed (i : σ) :
    coordinates k σ (TripleChart.edge k (A k σ) 0 2 (pairDiff k σ (X i))) =
      X (Sum.inl i) + X (Sum.inr i) := by
  rw [edge_diff]
  change coordinates k σ (p2 k σ (X i) - p0 k σ (X i)) = _
  have h : p2 k σ (X i) - p0 k σ (X i) = step01 k σ i + step12 k σ i := by
    rw [step01,step12]; abel
  rw [h,map_add,coord_step01,coord_step12]

def readJet (n : ℕ) (i j : Fin 3) (a : A k σ) : DJ k σ n :=
  jetEquiv k σ n (TripleChart.edgeJet k (A k σ) n i j
    (LocalChart.q k (A k σ) n (pairDiff k σ a)))

theorem read01 (n : ℕ) (i : σ) :
    readJet k σ n 0 1 (X i) = Ideal.Quotient.mk _ (X (Sum.inl i)) := by
  rw [readJet,TripleChart.edgeJet_q]
  exact (jet_repr k σ n _).trans (congrArg (Ideal.Quotient.mk _) (edge01_signed k σ i))

theorem read12 (n : ℕ) (i : σ) :
    readJet k σ n 1 2 (X i) = Ideal.Quotient.mk _ (X (Sum.inr i)) := by
  rw [readJet,TripleChart.edgeJet_q]
  exact (jet_repr k σ n _).trans (congrArg (Ideal.Quotient.mk _) (edge12_signed k σ i))

theorem read02 (n : ℕ) (i : σ) :
    readJet k σ n 0 2 (X i) = Ideal.Quotient.mk _ (X (Sum.inl i) + X (Sum.inr i)) := by
  rw [readJet,TripleChart.edgeJet_q]
  exact (jet_repr k σ n _).trans (congrArg (Ideal.Quotient.mk _) (edge02_signed k σ i))

/-- The actual order-two mixed term remains nonzero in successive
coordinate variableIdeal, with one variable from each short edge. -/
theorem mixed_coordinates_nonzero :
    Ideal.Quotient.mk (variableIdeal ℚ (Fin 2)^3)
      (((X (Sum.inl 0)) : D ℚ (Fin 2)) * X (Sum.inr 1)) ≠ 0 := by
  let e := jetEquiv ℚ (Fin 2) 2
  have h := e.injective.ne Test.actual_mixed_nonzero
  change e (Ideal.Quotient.mk _ (step01 ℚ (Fin 2) 0 * step12 ℚ (Fin 2) 1)) ≠ e 0 at h
  unfold e at h
  rw [jet_repr, map_mul, coord_step01, coord_step12, map_zero] at h
  exact h

end
end GLCJet.TripleCoordinates
