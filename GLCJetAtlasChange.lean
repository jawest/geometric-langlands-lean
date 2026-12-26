import GLCJetAtlasLift

/-! The coordinate transition preserves the unique endpoint lift
and intertwines all nine ordered choices of an edge. -/
open MvPolynomial
namespace GLCJet.Atlas
open MixedPairCoordinates
open EtalePolynomialFaces (edgeCoordinate)
open MixedTripleCoordinates (etaleTripleCoordinateEquiv)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1600
set_option maxRecDepth 2800

variable (k : Type u) [CommRing k] (σ τ B : Type u) [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
variable [Algebra.FormallyEtale (MvPolynomial σ k) B]
variable [Algebra (MvPolynomial τ k) B] [IsScalarTower k (MvPolynomial τ k) B]
variable [Algebra.FormallyEtale (MvPolynomial τ k) B]

abbrev Steps (ι : Type u) (A : Type u) [CommRing A] (n : ℕ) :=
  MvPolynomial ι A ⧸ variablesIdeal ι A ^ (n+1)

def changePair (n : ℕ) : Steps σ B n ≃+* Steps τ B n :=
  (etalePairCoordinateEquiv k σ B n).symm.trans (etalePairCoordinateEquiv k τ B n)

def changeTriple (n : ℕ) : Steps (σ ⊕ σ) B n ≃+* Steps (τ ⊕ τ) B n :=
  (etaleTripleCoordinateEquiv k σ B n).symm.trans (etaleTripleCoordinateEquiv k τ B n)

theorem change_left (n : ℕ) (b : B) :
    changePair k σ τ B n (Ideal.Quotient.mk _ (C b)) = Ideal.Quotient.mk _ (C b) := by
  rw [← left_image k σ B n b,changePair,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  exact left_image k τ B n b

theorem change_variable (n : ℕ) (i : σ) :
    changePair k σ τ B n (Ideal.Quotient.mk _ (X i)) =
      endpoint k τ B n (coord k σ B i) - Ideal.Quotient.mk _ (C (coord k σ B i)) := by
  rw [← delta_image k σ B n i,changePair,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,
    delta,map_sub,left_image]
  rfl

/-- Recognition of the changed endpoint only needs matching on the target chart
polynomial algebra and reduction. -/
theorem lift_change (n : ℕ) (f : B →+* Steps τ B n)
    (hp : ∀ p : MvPolynomial τ k, f (algebraMap (MvPolynomial τ k) B p) =
      endpoint k τ B n (algebraMap (MvPolynomial τ k) B p))
    (h0 : ∀ b, origin τ B n (f b) = Ideal.Quotient.mk _ (C b)) (b : B) :
    changePair k σ τ B n (endpoint k σ B n b) = f b := by
  rw [endpoint_unique k τ B n f hp h0]
  change etalePairCoordinateEquiv k τ B n
    ((etalePairCoordinateEquiv k σ B n).symm
      (etalePairCoordinateEquiv k σ B n (LocalChart.right k B n b))) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem change_right (n : ℕ) (b : B) :
    changePair k σ τ B n (endpoint k σ B n b) = endpoint k τ B n b :=
  lift_change k σ τ B n _ (fun _ => rfl) (endpoint_origin k τ B n) b

theorem change_edge (n : ℕ) (i j : Fin 3) (z : Steps σ B n) :
    changeTriple k σ τ B n (edgeCoordinate k σ B n i j z) =
      edgeCoordinate k τ B n i j (changePair k σ τ B n z) := by
  let a := (etalePairCoordinateEquiv k σ B n).symm z
  let h := TripleChart.edgeJet k B n i j
  let F := etaleTripleCoordinateEquiv k σ B n
  let G := etaleTripleCoordinateEquiv k τ B n
  let E := etalePairCoordinateEquiv k τ B n
  change G (F.symm (F (h a))) = G (h (E.symm (E a)))
  rw [RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]

end
end GLCJet.Atlas
