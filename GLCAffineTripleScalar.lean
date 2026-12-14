import GLCAffineTripleSheaf

/-! The scalar extensions associated to the three endpoint sheaves on the triple overlap. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
open GLCSchemeModulePullback GLCAffineTripleOverlap GLCAffineOverlapScheme
open GLCAffinePullbackNatural GLCAffineTildeBaseChangeMap GLCAffinePullbackHom
open GLCAffineTildeHomUnique
namespace GLCAffineTripleScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000

inductive Slot where
  | first
  | second
  | third

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "C" => (B ⊗[A] B)
local notation "T" => (C ⊗[A] B)

/-- The three insertions of a single factor into the triple tensor algebra. -/
def insertion : Slot → (B →ₐ[A] T)
  | .first => (ring₁₂ A B).comp (includeLeft : B →ₐ[A] C)
  | .second => (ring₁₂ A B).comp (includeRight : B →ₐ[A] C)
  | .third => includeRight

theorem insertion_first (b : B) :
    insertion A B .first b = (b ⊗ₜ[A] (1 : B)) ⊗ₜ[A] (1 : B) := rfl
theorem insertion_second (b : B) :
    insertion A B .second b = ((1 : B) ⊗ₜ[A] b) ⊗ₜ[A] (1 : B) := rfl
theorem insertion_third (b : B) :
    insertion A B .third b = (1 : C) ⊗ₜ[A] b := rfl

/-- A type synonym isolates the B-algebra structures, with the same underlying triple ring. -/
def SlotRing (_i : Slot) := T

instance (i : Slot) : CommRing (SlotRing A B i) := inferInstanceAs (CommRing T)
instance (i : Slot) : Algebra B (SlotRing A B i) :=
  (show B →+* SlotRing A B i from (insertion A B i).toRingHom).toAlgebra

theorem slot_algebraMap (i : Slot) (b : B) :
    (algebraMap B (SlotRing A B i) b : T) = insertion A B i b := rfl

/-- Actual endpoints used by the three transported transition maps. -/
def endpoint : Slot → (Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of B))
  | .first => pair₁₂ A B ≫ GLCAffineOverlapScheme.first A B
  | .second => pair₁₂ A B ≫ GLCAffineOverlapScheme.second A B
  | .third => point₃ A B

theorem endpoint_eq_spec (i : Slot) :
    endpoint A B i = Spec.map (CommRingCat.ofHom (algebraMap B (SlotRing A B i))) := by
  cases i with
  | first =>
    unfold endpoint pair₁₂ GLCAffineOverlapScheme.first
    rw [← Spec.map_comp]
    congr 1
  | second =>
    unfold endpoint pair₁₂ GLCAffineOverlapScheme.second
    rw [← Spec.map_comp]
    congr 1
  | third => rfl

variable (P : ModuleCat.{u} B) (i : Slot)
local notation "R" => SlotRing A B i
local notation "M" => GLCAffineLocalizedBaseChange.Over (S := R) P

/-- Each of the three actual endpoint pullbacks is the corresponding extension of scalars. -/
def endpointIso :
    (pull (endpoint A B i)).obj (tilde P) ≅ tilde M :=
  eqToIso (congrArg (fun f => (pull f).obj (tilde P)) (endpoint_eq_spec A B i)) ≪≫
    (pullToTensorNatIso (S := R)).app P

/-- On the affine ring model the actual transpose takes a global numerator to 1⊗m. -/
theorem endpoint_numerator (m : P) :
    (toPush (S := R) P).val.app (op ⊤) (numerator P ⊤ m) =
      numerator M ⊤ ((1 : R) ⊗ₜ[B] m) :=
  toPush_numerator (S := R) P m

end
end GLCAffineTripleScalar
