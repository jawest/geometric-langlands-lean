import GLCFinitePresentationDescent
import GLCAmitsurEffective
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Faithfully flat descent of finite projectivity

Finite presentation and flatness descend separately. This gives finite
projectivity of the actual equalizer of a scalar-extension coaction
when its underlying module is finite projective over the cover ring.
-/

open TensorProduct
open GLCAmitsurCoaction (Datum invariants)
open GLCAmitsurEffective (recover)

namespace GLCFiniteDescent
universe u v w
set_option autoImplicit false
set_option warningAsError true

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
  [Module.FaithfullyFlat A B]

section BaseChange
variable (M : Type w) [AddCommGroup M] [Module A M]

/-- A finite projective scalar extension forces the original module
to be finite projective, without a freeness or Noetherian hypothesis. -/
theorem finite_projective_of_baseChange
    (hfin : Module.Finite B (B ⊗[A] M)) (hproj : Module.Projective B (B ⊗[A] M)) :
    Module.Finite A M ∧ Module.Projective A M := by
  haveI : Module.FinitePresentation A M := finitePresentation_of_baseChange A B M
    (Module.finitePresentation_of_projective B (B ⊗[A] M))
  haveI : Module.Flat A M := Module.Flat.of_flat_tensorProduct A M B
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

/-- Finite projectivity can be tested on a faithfully flat scalar extension. -/
theorem finite_projective_baseChange_iff :
    (Module.Finite B (B ⊗[A] M) ∧ Module.Projective B (B ⊗[A] M)) ↔
      Module.Finite A M ∧ Module.Projective A M := by
  constructor
  · exact fun h => finite_projective_of_baseChange A B M h.1 h.2
  · rintro ⟨hfin, hproj⟩
    exact ⟨inferInstance, inferInstance⟩

end BaseChange

variable (P : Type w) [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]
  (D : Datum A B P)

/-- Recover the extended equalizer from P and descend finite projectivity
along A → B. The coaction need not come with a chosen trivialization. -/
theorem finite_projective_invariants (hfin : Module.Finite B P) (hproj : Module.Projective B P) :
    Module.Finite A (invariants A B P D) ∧ Module.Projective A (invariants A B P D) :=
  finite_projective_of_baseChange A B (invariants A B P D)
    (Module.Finite.equiv (recover A B P D).symm)
    (Module.Projective.of_equiv (recover A B P D).symm)

end GLCFiniteDescent
