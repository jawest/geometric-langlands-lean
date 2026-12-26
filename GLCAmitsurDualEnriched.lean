import GLCAmitsurDualCover
import GLCAmitsurEnrichedFunctor

/-! A single functional works for the whole family of underlying Hom spaces.
Only the homotopies on each Hom space are asserted. -/
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false

namespace GLCAmitsurDual
open GLCAmitsurEnriched GLCAmitsurDG

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

def HomRetracts (ε : B →ₗ[A] A) : Prop :=
  ∀ E F : Objects A,
    Strong (image B E F) (@GLCAmitsurDG.project A _ B _ _ E.val F.val E.property F.property ε)

theorem retracts_of_unit (ε : B →ₗ[A] A) (h : ε 1 = 1) : HomRetracts A B ε :=
  fun E F => hom_deformation B E F ε h

variable [Module.FaithfullyFlat A B]

theorem projective_retracts [Module.Projective A B] :
    ∃ ε : B →ₗ[A] A, ε 1 = 1 ∧ HomRetracts A B ε := by
  obtain ⟨ε,h⟩ := exists_functional A B
  exact ⟨ε,h,retracts_of_unit A B ε h⟩

theorem presented_retracts [Module.FinitePresentation A B] :
    ∃ ε : B →ₗ[A] A, ε 1 = 1 ∧ HomRetracts A B ε := by
  obtain ⟨ε,h⟩ := finite_presentation A B
  exact ⟨ε,h,retracts_of_unit A B ε h⟩

theorem noetherian_retracts [IsNoetherianRing A] [Module.Finite A B] :
    ∃ ε : B →ₗ[A] A, ε 1 = 1 ∧ HomRetracts A B ε := by
  letI := Module.finitePresentation_of_finite A B
  exact presented_retracts A B

theorem locally_free_retracts (t : Set A) (ht : Ideal.span t = ⊤) (h : FreeOn t B) :
    ∃ ε : B →ₗ[A] A, ε 1 = 1 ∧ HomRetracts A B ε := by
  obtain ⟨ε,e⟩ := LinearMap.range_eq_top.mp (local_unit_ideal t ht h) 1
  exact ⟨ε,e,retracts_of_unit A B ε e⟩

end GLCAmitsurDual
