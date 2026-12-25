import GLCJetTransportEndpointLaw
import GLCTriplePolynomialFaceMaps

open GLCJet.TripleCoordinates
open scoped GLCJet.TripleCoordinates

namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 200000

abbrev TripleCoordJet (n : ℕ) := DJ ℚ (Fin 2) n

/-- The actual two-point face pullback, conjugated by the signed
coordinate equivalences on both jet quotients. -/
def tripleEdgeCoord (n : ℕ) (i j : Fin 3) : CoordJet n →+* TripleCoordJet n :=
  (jetEquiv ℚ (Fin 2) n).toRingHom.comp
    ((GLCJet.TripleChart.edgeJet ℚ B n i j).toRingHom.comp
      (PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n).symm.toRingHom)

theorem tripleEdgeCoord_repr (n : ℕ) (i j : Fin 3) (p : Differences) :
    tripleEdgeCoord n i j (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (coordinateFace ℚ (Fin 2) i j p) := by
  let q := Ideal.Quotient.mk (PolyCoordinates.I ℚ (Fin 2) ^ (n+1))
  let E := PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n
  have h : E.symm (Ideal.Quotient.mk _ p) =
      q (PolyCoordinates.inverseCoordinate ℚ (Fin 2) p) := by
    apply E.injective
    rw [RingEquiv.apply_symm_apply]
    change _ = PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n
      (Ideal.Quotient.mk _ (PolyCoordinates.inverseCoordinate ℚ (Fin 2) p))
    rw [PolyCoordinates.truncatedCoordinate_repr]
    congr 1
    exact ((PolyCoordinates.coordinateEquiv ℚ (Fin 2)).apply_symm_apply p).symm
  unfold tripleEdgeCoord
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  change jetEquiv ℚ (Fin 2) n
    (GLCJet.TripleChart.edgeJet ℚ B n i j (E.symm (Ideal.Quotient.mk _ p))) = _
  rw [h]
  rfl

def tripleSource (n : ℕ) : B →+* TripleCoordJet n := (Ideal.Quotient.mk _).comp MvPolynomial.C

def tripleMiddle (n : ℕ) : B →+* TripleCoordJet n :=
  (Ideal.Quotient.mk _).comp (right1 ℚ (Fin 2)).toRingHom

def tripleStep (n : ℕ) (l : Fin 2 ⊕ Fin 2) : TripleCoordJet n :=
  Ideal.Quotient.mk _ (MvPolynomial.X l)

theorem triple_edge_01_source (n : ℕ) (a : B) :
    tripleEdgeCoord n 0 1 (sourceCoord n a) = tripleSource n a := by
  change tripleEdgeCoord n 0 1 (Ideal.Quotient.mk _ (MvPolynomial.C a)) = _
  rw [tripleEdgeCoord_repr, face01_constant]
  rfl

theorem triple_edge_12_source (n : ℕ) (a : B) :
    tripleEdgeCoord n 1 2 (sourceCoord n a) = tripleMiddle n a := by
  change tripleEdgeCoord n 1 2 (Ideal.Quotient.mk _ (MvPolynomial.C a)) = _
  rw [tripleEdgeCoord_repr, face12_constant]
  rfl

theorem triple_edge_02_source (n : ℕ) (a : B) :
    tripleEdgeCoord n 0 2 (sourceCoord n a) = tripleSource n a := by
  change tripleEdgeCoord n 0 2 (Ideal.Quotient.mk _ (MvPolynomial.C a)) = _
  rw [tripleEdgeCoord_repr, face02_constant]
  rfl

theorem triple_edge_01_step (n : ℕ) (l : Fin 2) :
    tripleEdgeCoord n 0 1 (increment n l) = tripleStep n (.inl l) := by
  rw [increment, tripleEdgeCoord_repr, face01_X]
  rfl

theorem triple_edge_12_step (n : ℕ) (l : Fin 2) :
    tripleEdgeCoord n 1 2 (increment n l) = tripleStep n (.inr l) := by
  rw [increment, tripleEdgeCoord_repr, face12_X]
  rfl

theorem triple_edge_02_step (n : ℕ) (l : Fin 2) :
    tripleEdgeCoord n 0 2 (increment n l) =
      tripleStep n (.inl l) + tripleStep n (.inr l) := by
  rw [increment, tripleEdgeCoord_repr, face02_X, map_add]
  rfl

end
end GLCJet.OrdinaryTransport
