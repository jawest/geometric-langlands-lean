import GLCFirstJetsActions
import Mathlib.LinearAlgebra.TensorProduct.Prod

open Algebra TensorProduct KaehlerDifferential
open scoped GLCJet.Diagonal
namespace GLCJet.Diagonal
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

local notation "J" => Parts k A
local notation "O" => Ω[A⁄k]
local notation "E" => splitEquiv k A

local instance : Module A J := Module.compHom J (left k A)

/-- Split principal parts as a module over the first algebra map. -/
def coordinates : J ≃ₗ[A] A × O where
  toFun x := (((E).symm x).fst, ((E).symm x).snd)
  invFun x := (E) ⟨x.1,x.2⟩
  left_inv x := (E).apply_symm_apply x
  right_inv x := (E).symm_apply_apply ⟨x.1,x.2⟩
  map_add' x y := by
    change (((E).symm (x+y)).fst, ((E).symm (x+y)).snd) = _
    rw [(E).symm.map_add]
    rfl
  map_smul' a x := by
    change (((E).symm (left k A a * x)).fst, ((E).symm (left k A a * x)).snd) = _
    have h := source_action k A a ((E).symm x).fst ((E).symm x).snd
    change (E).symm (left k A a * (E) ((E).symm x)) = _ at h
    rw [RingEquiv.apply_symm_apply] at h
    simp only [h]; rfl

variable (M : Type w) [AddCommGroup M] [Module A M]

/-- The underlying first-principal-parts coordinates after tensoring via
the first map. The second map acts non-diagonally in these coordinates. -/
def tensorCoordinates : J ⊗[A] M ≃ₗ[A] M × (O ⊗[A] M) :=
  TensorProduct.congr (coordinates k A) (LinearEquiv.refl A M) ≪≫ₗ
    TensorProduct.prodLeft A A A O M ≪≫ₗ
      (TensorProduct.lid A M).prodCongr (LinearEquiv.refl A _)

theorem tensorCoordinates_tmul (r : A) (w : O) (m : M) :
    tensorCoordinates k A M ((E) ⟨r,w⟩ ⊗ₜ[A] m) = (r • m, w ⊗ₜ[A] m) := by
  have h : coordinates k A ((E) ⟨r,w⟩) = (r,w) := by
    change (((E).symm ((E) ⟨r,w⟩)).fst, ((E).symm ((E) ⟨r,w⟩)).snd) = (r,w)
    rw [RingEquiv.symm_apply_apply]
    rfl
  change (TensorProduct.lid A M).prodCongr (LinearEquiv.refl A _)
    (TensorProduct.prodLeft A A A O M
      (TensorProduct.congr (coordinates k A) (LinearEquiv.refl A M) ((E) ⟨r,w⟩ ⊗ₜ[A] m))) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, h, TensorProduct.prodLeft_tmul]
  rfl

/-- Right multiplication is left-linear, so it acts on the actual tensor
of principal parts and the module. -/
def rightMul (a : A) : J →ₗ[A] J where
  toFun x := right k A a * x
  map_add' _ _ := mul_add _ _ _
  map_smul' c x := by
    change right k A a * (left k A c * x) = left k A c * (right k A a * x)
    rw [← mul_assoc, mul_comm (right k A a), mul_assoc]

def rightTensor (a : A) : J ⊗[A] M →ₗ[A] J ⊗[A] M :=
  TensorProduct.map (rightMul k A a) LinearMap.id

theorem coordinate_twist (a : A) (t : J ⊗[A] M) :
    tensorCoordinates k A M (rightTensor k A M a t) =
      (a • (tensorCoordinates k A M t).1,
       a • (tensorCoordinates k A M t).2 + D k A a ⊗ₜ[A] (tensorCoordinates k A M t).1) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [(rightTensor k A M a).map_zero, (tensorCoordinates k A M).map_zero]
    change (0 : M × (O ⊗[A] M)) = (a • 0, a • 0 + D k A a ⊗ₜ[A] (0 : M))
    rw [smul_zero, smul_zero, tmul_zero, add_zero]
    rfl
  | tmul z m =>
    obtain ⟨y,rfl⟩ := (E).surjective z
    have h := target_action k A a y.fst y.snd
    change (E).symm (right k A a * (E) y) = _ at h
    have q : right k A a * (E) y = (E) ⟨a*y.fst, a • y.snd + y.fst • D k A a⟩ := by
      rw [← h, (E).apply_symm_apply]
    change tensorCoordinates k A M (TensorProduct.map (rightMul k A a) LinearMap.id
      ((E) y ⊗ₜ[A] m)) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change tensorCoordinates k A M ((right k A a * (E) y) ⊗ₜ[A] m) = _
    rw [q, tensorCoordinates_tmul]
    have e : tensorCoordinates k A M ((E) y ⊗ₜ[A] m) =
        (y.fst • m, y.snd ⊗ₜ[A] m) := tensorCoordinates_tmul k A M y.fst y.snd m
    rw [e, mul_smul, add_tmul, ← TensorProduct.smul_tmul' a y.snd m, smul_tmul y.fst (D k A a) m]
  | add x y hx hy =>
    simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, smul_add, tmul_add]
    apply Prod.ext
    · rfl
    · exact add_add_add_comm
        (a • (tensorCoordinates k A M x).2) (D k A a ⊗ₜ[A] (tensorCoordinates k A M x).1)
        (a • (tensorCoordinates k A M y).2) (D k A a ⊗ₜ[A] (tensorCoordinates k A M y).1)

end
end GLCJet.Diagonal
