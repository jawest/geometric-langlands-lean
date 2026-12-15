import GLCAmitsurAlgebra
import GLCAmitsurRoundTrip

/-!
# The invariant algebra of a canonical scalar extension

The right inclusion lands in the invariant subalgebra over any base.
Faithful flatness makes it an algebra equivalence. Its scalar extension
cancels the recovery map on the original scalar-extended algebra.
-/

open TensorProduct

namespace GLCAmitsurAlgebra
noncomputable section
universe u v w z
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
local notation "E[" X "]" => (B ⊗[A] X)
local notation "I[" X "]" => invariants A B E[X] (canonical A B X)

section Base
variable (R : Type w) [CommRing R] [Algebra A R]

/-- The A-algebra map r ↦ 1 ⊗ r, restricted to the invariant subalgebra. -/
def baseInclusion : R →ₐ[A] I[R] :=
  (Algebra.TensorProduct.includeRight : R →ₐ[A] E[R]).codRestrict _ (fun _ => rfl)

@[simp] theorem baseInclusion_val (r : R) :
    (baseInclusion A B R r).val = (1 : B) ⊗ₜ[A] r := rfl

variable [Module.FaithfullyFlat A B]

/-- The module equalizer comparison gives bijectivity of the right inclusion. -/
def baseEquiv : R ≃ₐ[A] I[R] :=
  AlgEquiv.ofBijective (baseInclusion A B R) (GLCAmitsurRoundTrip.baseEquiv A B R).bijective

@[simp] theorem baseEquiv_val (r : R) :
    (baseEquiv A B R r).val = (1 : B) ⊗ₜ[A] r := rfl

/-- The inverse extracts the unique base element presenting an invariant. -/
theorem baseEquiv_symm_spec (x : I[R]) :
    (1 : B) ⊗ₜ[A] (baseEquiv A B R).symm x = x.val := by
  rw [← baseEquiv_val, AlgEquiv.apply_symm_apply]

/-- Extending the base comparison and then recovering is the identity
as a B-algebra map on the entire scalar extension. -/
theorem roundTrip :
    (recover A B E[R] (canonical A B R)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id B B) (baseEquiv A B R).toAlgHom) =
      AlgHom.id B E[R] := by
  apply AlgHom.ext
  intro x
  exact (recoverHom_apply A B E[R] (canonical A B R)
    (Algebra.TensorProduct.map (AlgHom.id B B) (baseEquiv A B R).toAlgHom x)).trans
      (GLCAmitsurRoundTrip.roundTrip A B R x)
end Base

variable {R : Type w} {S : Type z} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]

/-- Restriction of the actual tensor map 1 ⊗ f to canonical invariants. -/
def mapCanonicalInvariants (f : R →ₐ[A] S) : I[R] →ₐ[A] I[S] :=
  ((Algebra.TensorProduct.map (AlgHom.id A B) f).comp (I[R]).val).codRestrict _
    (fun x => (GLCAmitsurRoundTrip.mapInvariants A B
      (AlgebraTensorModule.lTensor B B f.toLinearMap)
      (GLCAmitsurRoundTrip.canonical_preserves A B f.toLinearMap) x).property)

@[simp] theorem mapCanonicalInvariants_val (f : R →ₐ[A] S) (x : I[R]) :
    (mapCanonicalInvariants A B f x).val =
      Algebra.TensorProduct.map (AlgHom.id A B) f x.val := rfl

/-- Naturality for arbitrary A-algebra maps between the base algebras. -/
theorem baseEquiv_natural [Module.FaithfullyFlat A B] (f : R →ₐ[A] S) :
    (mapCanonicalInvariants A B f).comp (baseEquiv A B R).toAlgHom =
      (baseEquiv A B S).toAlgHom.comp f := by
  apply AlgHom.ext
  intro r
  exact Subtype.ext rfl

end
end GLCAmitsurAlgebra
