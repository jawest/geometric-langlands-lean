import GLCJetProjLine

namespace GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
open GLC1.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 120000
local notation "P" => Polynomial ℚ
local notation "D" => Localization.Away (Polynomial.X : P)
local notation "i₀" => algebraMap P D
local notation "sp" A:max => Spec (CommRingCat.of A)

def readTwo : D →+* ℚ :=
  IsLocalization.Away.lift (Polynomial.X : P) (g := Polynomial.evalRingHom 2)
    (by change IsUnit (Polynomial.eval (2:ℚ) Polynomial.X); rw [Polynomial.eval_X]; norm_num)

theorem readTwo_on (p : P) : readTwo (i₀ p) = Polynomial.eval 2 p :=
  IsLocalization.Away.lift_eq _ _ _

theorem readTwo_Y : readTwo (reciprocal ℚ Polynomial.X) = 1/2 := by
  have h := congrArg readTwo (reciprocal_X ℚ)
  rw [map_mul,readTwo_on,Polynomial.eval_X,map_one] at h
  linarith

theorem ratio_control :
    readTwo (jointAway ℚ (Standard.first ℚ (Standard.ratio ℚ 0))) = 2 ∧
    readTwo (jointAway ℚ (Standard.second ℚ (Standard.ratio ℚ 1))) = 1/2 ∧
    readTwo (jointAway ℚ (Standard.second ℚ (Standard.ratio ℚ 1))) ≠ 2 := by
  rw [first_ratio,second_ratio,readTwo_on,Polynomial.eval_X,readTwo_Y]
  norm_num

def atCoord (r : ℚ) : sp ℚ ⟶ sp P := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom r))

theorem readTwo_first : Spec.map (CommRingCat.ofHom readTwo) ≫ firstEdge ℚ = atCoord 2 := by
  rw [firstEdge,basicIn,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have h : readTwo.comp (i₀) = Polynomial.evalRingHom 2 := RingHom.ext readTwo_on
  rw [h]; rfl

theorem readTwo_second :
    Spec.map (CommRingCat.ofHom readTwo) ≫ secondEdge ℚ = atCoord (1/2) := by
  rw [secondEdge,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have h : readTwo.comp (reciprocal ℚ) = Polynomial.evalRingHom (1/2) := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,reciprocal_C,readTwo_on,Polynomial.eval_C]
      exact Polynomial.eval_C.symm
    · exact readTwo_Y.trans Polynomial.eval_X.symm
  rw [h]; rfl

/-- [1:2] = [1/2:1] in the actual binary Proj. -/
theorem same_proj_point : atCoord 2 ≫ Standard.inclusion ℚ 0 =
    atCoord (1/2) ≫ Standard.inclusion ℚ 1 := by
  rw [← readTwo_first,← readTwo_second,Category.assoc,Category.assoc,(proj_square ℚ).w]

theorem same_zero_point : atCoord 2 ≫ zeroIn ℚ ≫ leg ℚ false =
    atCoord (1/2) ≫ zeroIn ℚ ≫ leg ℚ true := by
  rw [← standard_zero_chart,← standard_zero_chart,← Category.assoc,← Category.assoc]
  exact congrArg (fun f => f ≫ standardZero ℚ) same_proj_point

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
