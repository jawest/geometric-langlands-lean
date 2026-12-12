import GLCAmitsur
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Degree-zero Amitsur descent for elements of a base module

For a faithfully flat commutative algebra B over A and any A-module M,
the elements of B ⊗ M with equal images under the two insertions of 1
are precisely the elements 1 ⊗ m, uniquely. This is a comparison for
an already specified base module, not effectivity of descent data.
-/

open TensorProduct
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace GLCAmitsurModule

universe u v w

variable (A : Type u) (B : Type v) (M : Type w)
  [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M]

/-- The map sending a base section to its scalar extension. -/
noncomputable def unit : M →ₗ[A] B ⊗[A] M := TensorProduct.mk A B M 1

/-- Insert the unit on the outside. -/
noncomputable def faceZero : B ⊗[A] M →ₗ[A] B ⊗[A] (B ⊗[A] M) :=
  unit A B (B ⊗[A] M)

/-- Insert the unit next to the base module. -/
noncomputable def faceOne : B ⊗[A] M →ₗ[A] B ⊗[A] (B ⊗[A] M) :=
  (unit A B M).lTensor B

/-- The alternating difference of the two faces. -/
noncomputable def delta : B ⊗[A] M →ₗ[A] B ⊗[A] (B ⊗[A] M) :=
  { toFun := fun x => faceZero A B M x - faceOne A B M x
    map_add' := fun x y => by
      simp only [map_add]
      exact add_sub_add_comm (faceZero A B M x) (faceZero A B M y)
        (faceOne A B M x) (faceOne A B M y)
    map_smul' := fun r x => by simp only [map_smul, smul_sub, RingHom.id_apply] }

@[simp] theorem unit_apply (m : M) : unit A B M m = 1 ⊗ₜ[A] m := rfl

@[simp] theorem faceZero_apply (x : B ⊗[A] M) :
    faceZero A B M x = 1 ⊗ₜ[A] x := rfl

@[simp] theorem faceOne_tmul (b : B) (m : M) :
    faceOne A B M (b ⊗ₜ[A] m) = b ⊗ₜ[A] (1 ⊗ₜ[A] m) := rfl

@[simp] theorem delta_tmul (b : B) (m : M) :
    delta A B M (b ⊗ₜ[A] m) = 1 ⊗ₜ[A] (b ⊗ₜ[A] m) - b ⊗ₜ[A] (1 ⊗ₜ[A] m) := rfl

/-- Collapse the first two scalar factors by multiplication. -/
noncomputable def contract : B ⊗[A] (B ⊗[A] M) →ₗ[A] B ⊗[A] M :=
  (TensorProduct.map (LinearMap.mul' A B) LinearMap.id).comp
    (TensorProduct.assoc A B B M).symm.toLinearMap

@[simp] theorem contract_tmul (a b : B) (m : M) :
    contract A B M (a ⊗ₜ[A] (b ⊗ₜ[A] m)) = (a * b) ⊗ₜ[A] m := by
  simp [contract]

/-- The lower contraction retracts the augmented map after tensoring. -/
theorem contract_unit :
    (contract A B M).comp ((unit A B M).lTensor B) = LinearMap.id := by
  apply TensorProduct.ext'
  intro b m
  simp

/-- The upper contraction gives the degree-zero splitting identity. -/
theorem contract_delta :
    ∀ y : B ⊗[A] (B ⊗[A] M),
      contract A B (B ⊗[A] M) (((delta A B M).lTensor B) y) =
        y - ((unit A B M).lTensor B) (contract A B M y) := by
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b m =>
      simp only [LinearMap.lTensor_tmul, delta_tmul]
      let p : B ⊗[A] (B ⊗[A] M) := 1 ⊗ₜ[A] (b ⊗ₜ[A] m)
      let q : B ⊗[A] (B ⊗[A] M) := b ⊗ₜ[A] (1 ⊗ₜ[A] m)
      have h := TensorProduct.tmul_sub (R := A) a p q
      change contract A B (B ⊗[A] M) (a ⊗ₜ[A] (p - q)) = _
      letI : AddCommGroup (B ⊗[A] (B ⊗[A] M)) := TensorProduct.addCommGroup
      letI : AddCommGroup (B ⊗[A] (B ⊗[A] (B ⊗[A] M))) := TensorProduct.addCommGroup
      have hs := @LinearMap.map_sub A A
        (B ⊗[A] (B ⊗[A] (B ⊗[A] M))) (B ⊗[A] (B ⊗[A] M))
        inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        (RingHom.id A) (contract A B (B ⊗[A] M)) (a ⊗ₜ[A] p) (a ⊗ₜ[A] q)
      rw [h, hs]
      dsimp only [p, q]
      simp only [contract_tmul, mul_one, LinearMap.lTensor_tmul, unit_apply]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
      exact (add_sub_add_comm (a ⊗ₜ[A] x) (a ⊗ₜ[A] y)
        (((unit A B M).lTensor B) (contract A B M (a ⊗ₜ[A] x)))
        (((unit A B M).lTensor B) (contract A B M (a ⊗ₜ[A] y)))).symm
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    exact (add_sub_add_comm x y (((unit A B M).lTensor B) (contract A B M x))
      (((unit A B M).lTensor B) (contract A B M y))).symm

/-- Split exactness after applying B ⊗ -. No flatness is used here. -/
theorem tensor_exact :
    Function.Exact ((unit A B M).lTensor B) ((delta A B M).lTensor B) := by
  intro x
  constructor
  · intro hx
    have h := contract_delta A B M x
    rw [hx, map_zero] at h
    exact ⟨contract A B M x, (sub_eq_zero.mp h.symm).symm⟩
  · rintro ⟨y, rfl⟩
    have hz : ((delta A B M).lTensor B).comp ((unit A B M).lTensor B) = 0 := by
      apply TensorProduct.ext'
      intro b m
      simp
    exact LinearMap.congr_fun hz y

/-- Reflect exactness to the original module using faithful flatness. -/
theorem exact [Module.FaithfullyFlat A B] :
    Function.Exact (unit A B M) (delta A B M) :=
  @Module.FaithfullyFlat.lTensor_reflects_exact A B inferInstance inferInstance inferInstance
    M inferInstance inferInstance (B ⊗[A] M) inferInstance inferInstance
    (B ⊗[A] (B ⊗[A] M)) inferInstance inferInstance (unit A B M) (delta A B M) inferInstance
    (tensor_exact A B M)

theorem unit_injective [Module.FaithfullyFlat A B] :
    Function.Injective (unit A B M) :=
  Module.FaithfullyFlat.tensorProduct_mk_injective M

/-- Equalizing elements descend to unique elements of the given base module. -/
theorem equalizer [Module.FaithfullyFlat A B] (x : B ⊗[A] M) :
    faceZero A B M x = faceOne A B M x ↔ ∃! m : M, unit A B M m = x := by
  rw [← sub_eq_zero]
  change delta A B M x = 0 ↔ _
  rw [exact A B M x]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, hm, fun n hn => unit_injective A B M (hn.trans hm.symm)⟩
  · rintro ⟨m, hm, _⟩
    exact ⟨m, hm⟩

end GLCAmitsurModule
