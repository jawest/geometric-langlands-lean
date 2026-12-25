import GLCTriplePolynomialJetFaces

open Algebra TensorProduct MvPolynomial
open GLCJet.SecondDiagonal
namespace GLCJet.TripleCoordinates
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
variable (k : Type u) [CommRing k] (σ : Type v)

/-- A directed face expressed in polynomial difference coordinates. -/
def coordinateFace (i j : Fin 3) :
    GLCJet.PolyCoordinates.Differ k σ →ₐ[k] D k σ :=
  ((coordinates k σ).restrictScalars k).comp
    ((TripleChart.edge k (A k σ) i j).comp
      ((GLCJet.PolyCoordinates.inverseCoordinate k σ).restrictScalars k))

private theorem twoMap_left {C₀ : Type (max u v)} [CommRing C₀] [Algebra k C₀]
    (f g : A k σ →ₐ[k] C₀) (a : A k σ) :
    twoMap k (A k σ) f g (GLCJet.PolyCoordinates.lower k σ a) = f a := by
  change twoMap k (A k σ) f g (a ⊗ₜ[k] (1 : A k σ)) = _
  rw [twoMap_tmul,map_one,mul_one]

theorem face_constant (i j : Fin 3) (a : A k σ) :
    coordinateFace k σ i j (MvPolynomial.C a) =
      coordinates k σ (TripleChart.pointAt k (A k σ) i a) := by
  change coordinates k σ (TripleChart.edge k (A k σ) i j
      (GLCJet.PolyCoordinates.inverseCoordinate k σ (MvPolynomial.C a))) = _
  rw [GLCJet.PolyCoordinates.inverseCoordinate_C, TripleChart.edge, twoMap_left]

theorem face01_constant (a : A k σ) : coordinateFace k σ 0 1 (C a) = C a := by
  rw [face_constant]
  exact eval_point0 k σ a

theorem face12_constant (a : A k σ) : coordinateFace k σ 1 2 (C a) = right1 k σ a := by
  rw [face_constant]
  exact eval_point1 k σ a

theorem face02_constant (a : A k σ) : coordinateFace k σ 0 2 (C a) = C a := by
  rw [face_constant]
  exact eval_point0 k σ a

theorem face_X (i j : Fin 3) (z : σ) :
    coordinateFace k σ i j (X z) =
      coordinates k σ (TripleChart.edge k (A k σ) i j (pairDiff k σ (X z))) := by
  change coordinates k σ (TripleChart.edge k (A k σ) i j
      (GLCJet.PolyCoordinates.inverseCoordinate k σ (X z))) = _
  rw [GLCJet.PolyCoordinates.inverseCoordinate, MvPolynomial.aeval_X]
  rfl

theorem face01_X (z : σ) :
    coordinateFace k σ 0 1 (X z) = X (Sum.inl z) := by
  rw [face_X,edge01_signed]
theorem face12_X (z : σ) :
    coordinateFace k σ 1 2 (X z) = X (Sum.inr z) := by
  rw [face_X,edge12_signed]
theorem face02_X (z : σ) :
    coordinateFace k σ 0 2 (X z) = X (Sum.inl z) + X (Sum.inr z) := by
  rw [face_X,edge02_signed]

end
end GLCJet.TripleCoordinates
