import GLCAmitsurModule

/-!
# Faithfully flat descent of maps between specified base modules

A B-linear map between scalar extensions descends precisely when its
values on 1 ⊗ m equalize the two Čech faces. We also compare this test
with the actual commuting square for the second face. This does not
recover a base module from arbitrary descent data.
-/

open TensorProduct
open GLCAmitsurModule (unit faceZero faceOne)
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCAmitsurHom

universe u v w z

variable (A : Type u) (B : Type v) (M : Type w) (N : Type z)
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

local notation "E[" X "]" => (B ⊗[A] X)

/-- Pinned Mathlib scalar extension, retaining B-linearity. -/
noncomputable def extend (f : M →ₗ[A] N) : E[M] →ₗ[B] E[N] :=
  AlgebraTensorModule.lTensor B B f

@[simp] theorem extend_tmul (f : M →ₗ[A] N) (b : B) (m : M) :
    extend A B M N f (b ⊗ₜ[A] m) = b ⊗ₜ[A] f m := rfl

@[simp] theorem extend_unit (f : M →ₗ[A] N) (m : M) :
    extend A B M N f (unit A B M m) = unit A B N (f m) := rfl

/-- The condition for a map to send base elements to base elements. -/
def Compatible (F : E[M] →ₗ[B] E[N]) : Prop :=
  ∀ m, faceZero A B N (F (unit A B M m)) = faceOne A B N (F (unit A B M m))

theorem compatible_extend (f : M →ₗ[A] N) :
    Compatible A B M N (extend A B M N f) := by
  intro m
  rfl

/-- Insertion on the outside commutes with every B-linear map. -/
theorem faceZero_commutes (F : E[M] →ₗ[B] E[N]) (x : E[M]) :
    faceZero A B N (F x) = ((F.restrictScalars A).lTensor B) (faceZero A B M x) :=
  rfl

variable [Module.FaithfullyFlat A B]

private theorem existsValue (F : E[M] →ₗ[B] E[N]) (h : Compatible A B M N F) (m : M) :
    ∃ n : N, unit A B N n = F (unit A B M m) :=
  ((GLCAmitsurModule.equalizer A B N _).mp (h m)).exists

private noncomputable def value (F : E[M] →ₗ[B] E[N]) (h : Compatible A B M N F) (m : M) : N :=
  Classical.choose (existsValue A B M N F h m)

private theorem unit_value (F : E[M] →ₗ[B] E[N]) (h : Compatible A B M N F) (m : M) :
    unit A B N (value A B M N F h m) = F (unit A B M m) :=
  Classical.choose_spec (existsValue A B M N F h m)

/-- Reconstruct the unique linear map from the values on base elements. -/
noncomputable def descend (F : E[M] →ₗ[B] E[N]) (h : Compatible A B M N F) : M →ₗ[A] N where
  toFun := value A B M N F h
  map_add' m n := by
    apply GLCAmitsurModule.unit_injective A B N
    rw [unit_value, map_add, map_add, map_add, unit_value, unit_value]
  map_smul' a m := by
    apply GLCAmitsurModule.unit_injective A B N
    have hF : F (a • unit A B M m) = a • F (unit A B M m) :=
      (F.restrictScalars A).map_smul a (unit A B M m)
    rw [RingHom.id_apply, unit_value, map_smul, hF, map_smul, unit_value]

@[simp] theorem unit_descend (F : E[M] →ₗ[B] E[N])
    (h : Compatible A B M N F) (m : M) :
    unit A B N (descend A B M N F h m) = F (unit A B M m) :=
  unit_value A B M N F h m

theorem extend_descend (F : E[M] →ₗ[B] E[N]) (h : Compatible A B M N F) :
    extend A B M N (descend A B M N F h) = F := by
  apply AlgebraTensorModule.ext
  intro b m
  have hu := unit_descend A B M N F h m
  have hsmul : b • unit A B M m = b ⊗ₜ[A] m := by
    rw [GLCAmitsurModule.unit_apply, TensorProduct.smul_tmul']
    change (b * 1) ⊗ₜ[A] m = _
    rw [mul_one]
  rw [← hsmul]
  simp only [map_smul, extend_unit, hu]

theorem extend_injective : Function.Injective (extend A B M N) := by
  intro f g h
  apply LinearMap.ext
  intro m
  apply GLCAmitsurModule.unit_injective A B N
  simpa only [extend_unit] using LinearMap.congr_fun h (unit A B M m)

/-- A compatible map between given scalar extensions descends uniquely. -/
theorem compatible_iff_existsUnique (F : E[M] →ₗ[B] E[N]) :
    Compatible A B M N F ↔ ∃! f : M →ₗ[A] N, extend A B M N f = F := by
  constructor
  · intro h
    refine ⟨descend A B M N F h, extend_descend A B M N F h, ?_⟩
    intro g hg
    exact extend_injective A B M N (hg.trans (extend_descend A B M N F h).symm)
  · rintro ⟨f, rfl, _⟩
    exact compatible_extend A B M N f

/-- The second-face square detects and is detected by the base-element test. -/
theorem compatible_iff_faceOne (F : E[M] →ₗ[B] E[N]) :
    Compatible A B M N F ↔
      ∀ x : E[M], faceOne A B N (F x) =
        ((F.restrictScalars A).lTensor B) (faceOne A B M x) := by
  constructor
  · intro h x
    rw [← extend_descend A B M N F h]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b m => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro h m
    exact (h (unit A B M m)).symm

/-- The hom-set of base modules is the set of compatible maps upstairs. -/
noncomputable def comparison : (M →ₗ[A] N) ≃ {F : E[M] →ₗ[B] E[N] // Compatible A B M N F} where
  toFun f := ⟨extend A B M N f, compatible_extend A B M N f⟩
  invFun F := descend A B M N F.val F.property
  left_inv f := extend_injective A B M N
    (extend_descend A B M N (extend A B M N f) (compatible_extend A B M N f))
  right_inv F := Subtype.ext (extend_descend A B M N F.val F.property)

end GLCAmitsurHom
