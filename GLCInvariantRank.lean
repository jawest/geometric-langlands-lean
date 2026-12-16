import GLCFiniteProjectiveDescent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Fiber ranks of the invariant module

For q over p, the residue field map κ(p) → κ(q) identifies the extended
fiber of the invariants with the fiber of the supplied module at q.
The ranks agree because this is extension of scalars between fields.
Faithful flatness supplies a prime over every point of the base.
-/

open TensorProduct
open GLCAmitsurCoaction (Datum invariants)
open GLCAmitsurEffective (recover)

namespace GLCFiniteDescent
noncomputable section
universe u v w z
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable (A : Type u) [CommRing A]

local notation "κ[" x "]" => Ideal.ResidueField (PrimeSpectrum.asIdeal x)

/-- For a finite flat module the stalk is free, and reducing it to the
residue field computes its rank. -/
theorem rankAtStalk_eq_fiber (M : Type w) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Flat A M] (p : PrimeSpectrum A) :
    Module.rankAtStalk M p = Module.finrank κ[p] (κ[p] ⊗[A] M) := by
  let R := Localization.AtPrime p.asIdeal
  let L := LocalizedModule p.asIdeal.primeCompl M
  haveI : Module.Free R L := Module.free_of_flat_of_isLocalRing
  let e : L ≃ₗ[R] R ⊗[A] M := LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M
  let c : κ[p] ⊗[R] L ≃ₗ[κ[p]] κ[p] ⊗[A] M :=
    (AlgebraTensorModule.congr (LinearEquiv.refl κ[p] κ[p]) e).trans
      (AlgebraTensorModule.cancelBaseChange A R κ[p] κ[p] M)
  have h := c.finrank_eq
  rw [Module.finrank_baseChange] at h
  exact h

variable (B : Type v) [CommRing B] [Algebra A B]

section Fibers
variable {M : Type w} {N : Type z} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module B N] (e : B ⊗[A] M ≃ₗ[B] N) (q : PrimeSpectrum B)

local notation "p₀" => RingHom.specComap (algebraMap A B) q
local notation "ι" => Ideal.ResidueField.mapₐ (PrimeSpectrum.asIdeal p₀) (PrimeSpectrum.asIdeal q) rfl

/-- The scalar extension uses the canonical map of residue fields at q
and its contraction. The last map extends the supplied comparison. -/
def residueComparison :
    letI : Algebra κ[p₀] κ[q] := (ι).toAlgebra
    κ[q] ⊗[κ[p₀]] (κ[p₀] ⊗[A] M) ≃ₗ[κ[q]] κ[q] ⊗[B] N :=
  letI : Algebra κ[p₀] κ[q] := (ι).toAlgebra
  haveI : IsScalarTower A κ[p₀] κ[q] := IsScalarTower.of_algHom ι
  (AlgebraTensorModule.cancelBaseChange A κ[p₀] κ[q] κ[q] M).trans
    ((AlgebraTensorModule.cancelBaseChange A B κ[q] κ[q] M).symm.trans
      (AlgebraTensorModule.congr (LinearEquiv.refl κ[q] κ[q]) e))

/-- On a pure tensor the first two coefficients multiply through the
residue field map, and the module element enters the supplied comparison. -/
theorem residueComparison_tmul (z : κ[q]) (a : κ[p₀]) (x : M) :
    letI : Algebra κ[p₀] κ[q] := (ι).toAlgebra
    residueComparison A B e q (z ⊗ₜ[κ[p₀]] (a ⊗ₜ[A] x)) =
      (a • z) ⊗ₜ[B] e ((1 : B) ⊗ₜ[A] x) := by
  rfl

include e in
theorem fiber_finrank_eq :
    Module.finrank κ[p₀] (κ[p₀] ⊗[A] M) = Module.finrank κ[q] (κ[q] ⊗[B] N) := by
  letI : Algebra κ[p₀] κ[q] := (ι).toAlgebra
  have h := (residueComparison A B e q).finrank_eq
  rw [Module.finrank_baseChange] at h
  exact h

end Fibers

variable (P : Type w) [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]
  (D : Datum A B P)

local notation "I" => invariants A B P D

/-- The comparison on actual fibers only needs flatness for recovery. -/
theorem invariant_fiber_finrank [Module.Flat A B] (q : PrimeSpectrum B) :
    let p := (algebraMap A B).specComap q
    Module.finrank κ[p] (κ[p] ⊗[A] I) = Module.finrank κ[q] (κ[q] ⊗[B] P) :=
  fiber_finrank_eq A B (recover A B P D) q

variable [Module.FaithfullyFlat A B]

/-- At each point upstairs the rank of the recovered finite projective
module at the contracted prime is the supplied module's rank. -/
theorem rankAtStalk_invariants (hfin : Module.Finite B P) (hproj : Module.Projective B P)
    (q : PrimeSpectrum B) :
    Module.rankAtStalk I ((algebraMap A B).specComap q) = Module.rankAtStalk P q := by
  obtain ⟨hi, hp⟩ := finite_projective_invariants A B P D hfin hproj
  rw [rankAtStalk_eq_fiber, rankAtStalk_eq_fiber]
  exact invariant_fiber_finrank A B P D q

/-- Every prime downstairs has a lift, so a constant rank upstairs
descends to the actual invariant module. -/
theorem constant_rank_invariants_iff (hfin : Module.Finite B P) (hproj : Module.Projective B P)
    (n : ℕ) :
    (∀ p : PrimeSpectrum A, Module.rankAtStalk I p = n) ↔
      ∀ q : PrimeSpectrum B, Module.rankAtStalk P q = n := by
  constructor
  · intro h q
    rw [← rankAtStalk_invariants A B P D hfin hproj]
    exact h _
  · intro h p
    obtain ⟨q, rfl⟩ := PrimeSpectrum.specComap_surjective_of_faithfullyFlat (B := B) p
    exact (rankAtStalk_invariants A B P D hfin hproj q).trans (h q)

/-- With a specified constant fiber dimension on the cover, the invariant
equalizer is finite projective with that same dimension at every base prime. -/
theorem finite_projective_constant_fiber_rank
    (hfin : Module.Finite B P) (hproj : Module.Projective B P) (n : ℕ)
    (h : ∀ q : PrimeSpectrum B, Module.finrank κ[q] (κ[q] ⊗[B] P) = n) :
    Module.Finite A I ∧ Module.Projective A I ∧
      ∀ p : PrimeSpectrum A, Module.finrank κ[p] (κ[p] ⊗[A] I) = n := by
  obtain ⟨hi, hp⟩ := finite_projective_invariants A B P D hfin hproj
  refine ⟨hi, hp, ?_⟩
  simp_rw [← rankAtStalk_eq_fiber] at h ⊢
  exact (constant_rank_invariants_iff A B P D hfin hproj n).mpr h

end
end GLCFiniteDescent
