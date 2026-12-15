import GLCAmitsurEffective

/-!
# Recovery of a commutative algebra from a scalar-extension coaction

For A → B → C, take a B-algebra coaction on C with the counit and
coassociativity identities of the module comparison. Its invariant
A-subalgebra is defined before imposing flatness. If B is flat over A,
the canonical map from its scalar extension is a B-algebra equivalence.
-/

open TensorProduct

namespace GLCAmitsurAlgebra
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

variable (A : Type u) (B : Type v) (C : Type w)
  [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- A multiplicative coaction, with B acting on the first tensor factor.
The two iterated maps in coassociativity are 1 ⊗ ρ and 1 ⊗ (c ↦ 1 ⊗ c). -/
structure Datum [Algebra B C] [IsScalarTower A B C] where
  rho : C →ₐ[B] B ⊗[A] C
  counit_rho : ∀ c, GLCAmitsurCoaction.counit A B C (rho c) = c
  coassoc : ∀ c, AlgebraTensorModule.lTensor B B (rho.toLinearMap.restrictScalars A) (rho c) =
    AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B C) (rho c)

/-- Scalar extension of a commutative A-algebra has the canonical
multiplicative coaction inserting one in the middle. -/
def canonical : Datum A B (B ⊗[A] C) where
  rho := Algebra.TensorProduct.map (AlgHom.id B B) Algebra.TensorProduct.includeRight
  counit_rho := (GLCAmitsurEffective.canonical A B C).counit_rho
  coassoc := (GLCAmitsurEffective.canonical A B C).coassoc

@[simp] theorem canonical_tmul (b : B) (c : C) :
    (canonical A B C).rho (b ⊗ₜ[A] c) = b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] c) := rfl

section Tower
variable [Algebra B C] [IsScalarTower A B C]
variable (D : Datum A B C)

/-- Forget the multiplication, retaining the same two identities. -/
def linearDatum : GLCAmitsurCoaction.Datum A B C where
  rho := D.rho.toLinearMap
  counit_rho := D.counit_rho
  coassoc := D.coassoc

/-- Equalize the coaction and the right inclusion as A-algebra maps. -/
def invariants : Subalgebra A C :=
  AlgHom.equalizer (D.rho.restrictScalars A) Algebra.TensorProduct.includeRight

local notation "I" => invariants A B C D
local notation "d" => linearDatum A B C D

@[simp] theorem mem_invariants (c : C) :
    c ∈ I ↔ D.rho c = (1 : B) ⊗ₜ[A] c := Iff.rfl

theorem invariants_toSubmodule :
    (I).toSubmodule = GLCAmitsurCoaction.invariants A B C d := rfl

/-- The canonical algebra map induced by the B-action and invariant inclusion. -/
def recoverHom : B ⊗[A] I →ₐ[B] C :=
  Algebra.TensorProduct.lift (Algebra.ofId B C) (I).val (fun _ _ => Commute.all _ _)

@[simp] theorem recoverHom_tmul (b : B) (i : I) :
    recoverHom A B C D (b ⊗ₜ[A] i) = algebraMap B C b * i.val := rfl

variable [Module.Flat A B]

/-- The canonical algebra map is the linear recovery map on all tensors. -/
theorem recoverHom_apply (x : B ⊗[A] I) :
    recoverHom A B C D x = GLCAmitsurEffective.recover A B C d x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b i =>
    rw [recoverHom_tmul, GLCAmitsurEffective.recover_tmul, Algebra.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Flatness of B over A suffices for recovery of the supplied B-algebra. -/
def recover : B ⊗[A] I ≃ₐ[B] C :=
  AlgEquiv.ofBijective (recoverHom A B C D) (by
    have e : ⇑(recoverHom A B C D) = ⇑(GLCAmitsurEffective.recover A B C d) :=
      funext (recoverHom_apply A B C D)
    rw [e]
    exact (GLCAmitsurEffective.recover A B C d).bijective)

@[simp] theorem recover_tmul (b : B) (i : I) :
    recover A B C D (b ⊗ₜ[A] i) = algebraMap B C b * i.val := rfl

/-- Recovery carries the canonical multiplicative coaction to the supplied
one, as an equality of B-algebra maps into the overlap algebra. -/
theorem recover_compatible :
    D.rho.comp (recover A B C D).toAlgHom =
      (Algebra.TensorProduct.map (AlgHom.id B B)
        ((recover A B C D).toAlgHom.restrictScalars A)).comp (canonical A B I).rho := by
  have e : (recover A B C D).toLinearMap =
      (GLCAmitsurEffective.recover A B C d).toLinearMap :=
    LinearMap.ext (recoverHom_apply A B C D)
  apply AlgHom.ext
  intro x
  change D.rho ((recover A B C D).toLinearMap x) =
    AlgebraTensorModule.lTensor B B ((recover A B C D).toLinearMap.restrictScalars A)
      ((GLCAmitsurEffective.canonical A B I).rho x)
  rw [e]
  exact GLCAmitsurEffective.recover_compatible A B C d x

end Tower
end
end GLCAmitsurAlgebra
