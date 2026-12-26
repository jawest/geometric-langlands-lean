import GLCJetCurlEdge

/-! The antisymmetric part of the two directed products is intrinsic
curvature in coordinates. No Taylor expansion of the supplied matrix is
used, and the unknown order-two term of the long edge cancels. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Curl
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open TrivSqZeroExt
variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
variable (X Y : Derivation k A A)
local notation "J" => Jets k A 2
local notation "π₁" => GraphShear.cut k A (show 1 ≤ 2 by decide)
local notation "e₀₁" => GraphShear.face k A (d := 2) 0 1
local notation "e₁₂" => GraphShear.face k A (d := 2) 1 2
local notation "e₀₂" => GraphShear.face k A (d := 2) 0 2
local notation "ε" => aug k A 2

variable {m : Type} [Fintype m] [DecidableEq m] (T : Matrix m m (Jets k A 2))

def corner : Matrix m m A := Matrix.map ((e₀₁).mapMatrix T * (e₁₂).mapMatrix T : Matrix m m (TripleChart.Jets k A 2)) (read X Y)

theorem corner_formula_raw : corner X Y T =
    (ε).toRingHom.mapMatrix T * (T.map (speed Y)).map X + T.map (speed X) * T.map (speed Y) := by
  apply Matrix.ext
  intro a b
  simp only [corner,Matrix.map_apply,Matrix.mul_apply,map_sum,RingHom.mapMatrix_apply,
    Matrix.add_apply,product,Finset.sum_add_distrib]
  rfl

theorem difference (hn : (ε).toRingHom.mapMatrix T = 1) :
    corner X Y T - corner Y X T =
      Rectangle.mixed X Y (T.map (speed X)) (T.map (speed Y)) := by
  rw [corner_formula_raw,corner_formula_raw,hn,Matrix.one_mul,Matrix.one_mul]
  rfl

theorem vanishes (h : Function.Commute X Y) (hn : (ε).toRingHom.mapMatrix T = 1)
    (hc : GraphShear.cocycle k A T) :
    Rectangle.mixed X Y (T.map (speed X)) (T.map (speed Y)) = 0 := by
  rw [← difference X Y T hn,sub_eq_zero]
  unfold corner
  rw [hc]
  exact Matrix.ext fun a b => direct X Y h _

end
end GLCJet.Curl
