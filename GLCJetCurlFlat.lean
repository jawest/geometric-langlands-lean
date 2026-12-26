import GLCJetCurlFrame
import GLCJetCurlMixed

/-! Reverse implication for independently supplied order-one and
order-two data. The truncation equality is in the free module basis.
The conclusion concerns the intrinsic exterior-square curvature. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Curl
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 330000
set_option synthInstance.maxSize 600
set_option synthInstance.maxHeartbeats 35000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
variable {m : Type} [Fintype m] [DecidableEq m]
local notation "L" => AlgHom.toRingHom (left k A 1)
local notation "P" => AlgHom.toRingHom (right k A 1)
local notation "V" => (m → A)
local notation "J" => Jets k A 1
local notation "π₁" => GraphShear.cut k A (show 1 ≤ 2 by decide)

variable [Algebra (MvPolynomial (Fin 2) k) A] [IsScalarTower k (MvPolynomial (Fin 2) k) A]
  [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) A]
omit [Algebra (MvPolynomial (Fin 2) k) A] [IsScalarTower k (MvPolynomial (Fin 2) k) A]
  [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) A] in
theorem speed_matrix (T : Matrix m m (Jets k A 2)) (X : Derivation k A A) :
    T.map (speed X) =
      ((π₁).mapMatrix T).map (fun z => X.liftKaehlerDifferential (Reverse.coeff k A z)) := by
  apply Matrix.ext
  intro a b
  change speed X (T a b) = X.liftKaehlerDifferential (Reverse.coeff k A (π₁ (T a b)))
  rfl
variable (E : Pull (right k A 1).toRingHom (m → A) ≃ₗ[Jets k A 1] Pull (left k A 1).toRingHom (m → A))
  (T : Matrix m m (Jets k A 2))
  (hcut : (GraphShear.cut k A (show 1 ≤ 2 by decide)).mapMatrix T = entries (k:=k) (A:=A) (m:=m) E)

include hcut in
theorem read_speed (i : Fin 2) :
    ChartForms.coefficients k A (Reverse.recover k A E) i = T.map (speed (Rectangle.axis k A i)) := by
  rw [speed_matrix,hcut,read_matrix]

include hcut in
theorem recovered_flat
    (h : extend (aug k A 1).toRingHom (p := P) (q := L) (p' := RingHom.id A)
      (q' := RingHom.id A) (aug_right k A 1) (aug_left k A 1) E =
        LinearEquiv.refl A (Pull (RingHom.id A) V))
    (hn : (aug k A 2).toRingHom.mapMatrix T = 1)
    (hc : GraphShear.cocycle k A T) :
    GLCCurveFlat.Flat (Reverse.recover k A E) (Reverse.leibniz k A E h) := by
  apply (ChartForms.flat_iff k A _ (Reverse.leibniz k A E h)).mpr
  exact (congrArg₂ (Rectangle.mixed (Rectangle.axis k A 0) (Rectangle.axis k A 1))
    (read_speed (k:=k) (A:=A) E T hcut 0) (read_speed (k:=k) (A:=A) E T hcut 1)).trans
    (vanishes _ _ T (Rectangle.axis_commute k A) hn hc)

end
end GLCJet.Curl
