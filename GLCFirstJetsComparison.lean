import GLCFirstJetsTensor
import GLCFirstJetsModel

open TensorProduct KaehlerDifferential
namespace GLCJet.Diagonal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000

variable (k A M : Type u) [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M]

local notation "J" => Parts k A
local notation "O" => Ω[A⁄k]

/-- An opt-in type synonym separates the second action on principal parts
from the first action used to form the balanced tensor. -/
def RightPrincipalParts := by
  letI : Module A J := Module.compHom J (left k A)
  exact J ⊗[A] M

local notation "P" => RightPrincipalParts k A M
local notation "T" => Jet k A M

instance : AddCommGroup P :=
  letI : Module A J := Module.compHom J (left k A)
  inferInstanceAs (AddCommGroup (J ⊗[A] M))

instance : SMul A P := ⟨fun a t => rightTensor k A M a t⟩

def additiveComparison : P ≃+ T := (tensorCoordinates k A M).toAddEquiv

theorem comparison_smul (a : A) (p : P) :
    additiveComparison k A M (a • p) = a • additiveComparison k A M p :=
  coordinate_twist k A M a p

instance : Module A P :=
  Function.Injective.module A (additiveComparison k A M).toAddMonoidHom
    (additiveComparison k A M).injective (comparison_smul k A M)

def jetComparison : P ≃ₗ[A] T :=
  { additiveComparison k A M with map_smul' := comparison_smul k A M }

local instance : Module A J := Module.compHom J (left k A)

def augmentationLinear : J →ₗ[A] A where
  toFun := augmentation k A
  map_add' x y := (augmentation k A).map_add x y
  map_smul' a x := by
    change augmentation k A (left k A a * x) = a * augmentation k A x
    rw [map_mul (augmentation k A), augmentation_left]

def augmentationTensor : P →+ M :=
  ((TensorProduct.lid A M).toLinearMap.comp
    (TensorProduct.map (augmentationLinear k A) LinearMap.id)).toAddMonoidHom

/-- The projection of the jet comparison is the actual tensor of the
diagonal augmentation, not an independently chosen map. -/
theorem comparison_augmentation (t : P) :
    projection k A M (jetComparison k A M t) = augmentationTensor k A M t := by
  change (tensorCoordinates k A M t).1 = augmentationTensor k A M t
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [(tensorCoordinates k A M).map_zero, (augmentationTensor k A M).map_zero]
    rfl
  | tmul z m =>
    obtain ⟨y,rfl⟩ := (splitEquiv k A).surjective z
    have e : tensorCoordinates k A M (splitEquiv k A y ⊗ₜ[A] m) =
        (y.fst • m, y.snd ⊗ₜ[A] m) := tensorCoordinates_tmul k A M y.fst y.snd m
    rw [e]
    change y.fst • m = TensorProduct.lid A M
      (TensorProduct.map (augmentationLinear k A) LinearMap.id (splitEquiv k A y ⊗ₜ[A] m))
    rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]
    change y.fst • m = augmentation k A (splitHom k A y) • m
    rw [splitHom_aug]
  | add x y hx hy =>
    rw [(tensorCoordinates k A M).map_add, (augmentationTensor k A M).map_add]
    change (tensorCoordinates k A M x).1 + (tensorCoordinates k A M y).1 = _
    rw [hx, hy]

end
end GLCJet.Diagonal
