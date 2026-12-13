import GLCAffinePairing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime

/-!
# Rank-one fibers from a compatible perfect evaluation pairing

An isomorphism from a tensor product of two modules to the base ring
remains an isomorphism after any scalar extension, including the
nonflat extension to a residue field. Over a field the product of the
two dimensions is then one. We do not assert ambient local freeness
or construct a perfect pairing from arbitrary descent data here.
-/

open TensorProduct GLCAffinePairing
set_option warningAsError true

namespace GLCRankOneFiber

noncomputable section
universe u v w z k
variable (A : Type u) (M : Type v) (N : Type w)
  [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Extending a perfect evaluation pairing is an isomorphism over any A-algebra. -/
def extendPairingEquiv (C : Type k) [CommRing C] [Algebra A C]
    (f : M ⊗[A] N ≃ₗ[A] A) : (C ⊗[A] M) ⊗[C] (C ⊗[A] N) ≃ₗ[C] C :=
  ((tensorCompare A C M N).trans (GLCAmitsurIso.extend A C (M ⊗[A] N) A f)).trans
    (AlgebraTensorModule.rid A C C)

@[simp] theorem extendPairingEquiv_toLinearMap (C : Type k) [CommRing C] [Algebra A C]
    (f : M ⊗[A] N ≃ₗ[A] A) :
    (extendPairingEquiv A M N C f).toLinearMap = extendPairing A C M N f.toLinearMap := by
  apply LinearMap.ext
  intro x
  rfl

/-- Both module fibers over any field-valued point have dimension one. -/
theorem field_finranks (K : Type k) [Field K] [Algebra A K]
    (f : M ⊗[A] N ≃ₗ[A] A) :
    Module.finrank K (K ⊗[A] M) = 1 ∧ Module.finrank K (K ⊗[A] N) = 1 := by
  have h := (extendPairingEquiv A M N K f).finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_self] at h
  exact ⟨Nat.dvd_one.mp ⟨_, h.symm⟩, Nat.dvd_one.mp ⟨_, h.symm.trans (Nat.mul_comm _ _)⟩⟩

variable (B : Type z) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
local notation "E[" X "]" => (B ⊗[A] X)

/-- A compatible perfect pairing on specified extensions descends to a perfect pairing. -/
def descendPairingEquiv (F : E[M] ⊗[B] E[N] →ₗ[B] B)
    (h : Compatible A B M N F) (hF : Function.Bijective F) : M ⊗[A] N ≃ₗ[A] A :=
  LinearEquiv.ofBijective _ ((bijective_descendPairing_iff A B M N F h).mpr hF)

/-- Descended perfect pairings give rank one at every field-valued point of the base. -/
theorem field_finranks_of_compatible (K : Type k) [Field K] [Algebra A K]
    (F : E[M] ⊗[B] E[N] →ₗ[B] B) (h : Compatible A B M N F) (hF : Function.Bijective F) :
    Module.finrank K (K ⊗[A] M) = 1 ∧ Module.finrank K (K ⊗[A] N) = 1 :=
  field_finranks A M N K (descendPairingEquiv A M N B F h hF)

/-- In particular the actual residue-field fibers at a prime of A have rank one. -/
theorem residue_finranks_of_compatible (p : Ideal A) [p.IsPrime]
    (F : E[M] ⊗[B] E[N] →ₗ[B] B) (h : Compatible A B M N F) (hF : Function.Bijective F) :
    let κ := IsLocalRing.ResidueField (Localization.AtPrime p)
    Module.finrank κ (κ ⊗[A] M) = 1 ∧ Module.finrank κ (κ ⊗[A] N) = 1 :=
  field_finranks_of_compatible A M N B (IsLocalRing.ResidueField (Localization.AtPrime p)) F h hF

end
end GLCRankOneFiber
