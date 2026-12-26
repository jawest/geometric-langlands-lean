import GLCJetSymLine

/-! Prove the constraints horizontal using the two summands computed
from the first jet. The associator keeps all three summands in order. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue CategoryTheory
namespace GLCJet.Tower.Sym
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 220000
open Cat Ten

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable {U : Atlas k R s A}
variable (X Y Z : Conn U)

theorem left_h :
    Horizontal (tensorObj (line U) X).op.op X.op.op (TensorProduct.lid R X.base.M).toLinearMap := by
  apply backwards (C := X.op) (H := (tensorObj (line U) X).op) (TensorProduct.lid R X.base.M).symm
  intro x
  change (tensorObj (line U) X).op.op ((1:R) ⊗ₜ[R] x) = _
  erw [tensor_formula (line U) X,show (line U).op.op (1:R) = 0 from scalar_one k R,
    map_zero,zero_add]
  rfl

theorem right_h :
    Horizontal (tensorObj X (line U)).op.op X.op.op (TensorProduct.rid R X.base.M).toLinearMap := by
  apply backwards (C := X.op) (H := (tensorObj X (line U)).op) (TensorProduct.rid R X.base.M).symm
  intro x
  change (tensorObj X (line U)).op.op (x ⊗ₜ[R] (1:R)) = _
  erw [tensor_formula X (line U),show (line U).op.op (1:R) = 0 from scalar_one k R,
    map_zero,add_zero]
  rfl

theorem swap_h :
    Horizontal (tensorObj X Y).op.op (tensorObj Y X).op.op
      (TensorProduct.comm R X.base.M Y.base.M).toLinearMap := by
  intro z
  change X.base.M ⊗[R] Y.base.M at z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul x y =>
    change (tensorObj Y X).op.op (y ⊗ₜ[R] x) = _
    erw [tensor_formula Y X,tensor_formula X Y,map_add,add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · generalize X.op.op x = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v a b => simp only [map_add,a,b]
      | tmul _ _ => rfl
    · generalize Y.op.op y = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v a b => simp only [map_add,a,b]
      | tmul _ _ => rfl

theorem assoc_h :
    Horizontal (tensorObj (tensorObj X Y) Z).op.op (tensorObj X (tensorObj Y Z)).op.op
      (TensorProduct.assoc R X.base.M Y.base.M Z.base.M).toLinearMap := by
  intro z
  change (X.base.M ⊗[R] Y.base.M) ⊗[R] Z.base.M at z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul t p =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_tmul,map_add,ha,hb]
    | tmul x y =>
      change (tensorObj X (tensorObj Y Z)).op.op (x ⊗ₜ[R] (y ⊗ₜ[R] p)) = _
      erw [tensor_formula X (tensorObj Y Z),tensor_formula Y Z,
        tensor_formula (tensorObj X Y) Z,tensor_formula X Y]
      simp only [map_add,add_assoc]
      refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
      · generalize X.op.op x = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add u v a b => simp only [map_add,a,b]
        | tmul _ _ => rfl
      · generalize Y.op.op y = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add u v a b => simp only [map_add,a,b]
        | tmul _ _ => rfl
      · generalize Z.op.op p = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add u v a b => simp only [map_add,a,b]
        | tmul _ _ => rfl

end
end GLCJet.Tower.Sym
