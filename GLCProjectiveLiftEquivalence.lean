import GLCProjectiveLiftFull
import GLCProjectiveLiftStandard
import GLCProjectiveInfClassify

/-! Removing the affine basis choices preserves the whole unframed groupoid, including its scalar automorphisms. This uses the stated chart and overlap module hypotheses. -/

open CategoryTheory
namespace GLC1.ProjectiveLine.InfLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber P
local notation "W" => DualNumber L

variable {k}

def atlasEquivalence (s : System k) : Atlas k ≌ Line k .geometric false := by
  letI : (display s).IsEquivalence := {
    faithful := ⟨fun {U V} {f g} h => show_injective (s U) (s V) (a₁ := f) (a₂ := g) h⟩
    full := ⟨fun {U V} a => show_surjective (s U) (s V) a⟩
    essSurj := ⟨fun x => ⟨standard x,
      ⟨switchBasis (standard x) (s _) (standardOne x) ≪≫ eqToIso (recover x)⟩⟩⟩ }
  exact (display s).asEquivalence

def unbasedClassification (k : Type u) [Field k] :
    Atlas k ≌ SingleObj (Multiplicative k) :=
  (atlasEquivalence (chooseAll k)).trans (unframed k)

/-- In particular each affine factor, considered separately, acquires a
basis, and its choices are parametrized exactly by one polynomial. -/
theorem individual_chart {M : Type u} [AddCommGroup M] [Module (DualNumber k[X]) M]
    [Module.Projective (DualNumber k[X]) M] (q : Reduction (thick k[X]) M) :
    ∃ e : Basis Unit (DualNumber k[X]) M, q.read (e ()) = 1 ∧
      ∀ m : Lift q, ∃! a : k[X], (step a).val • e () = m.val := by
  let y := pick q
  refine ⟨singleBasis q y, ?_, ?_⟩
  · rw [singleBasis_apply, y.property]
  intro m
  rw [singleBasis_apply]
  refine ⟨(generators q y).symm m, congrArg Subtype.val ((generators q y).apply_symm_apply _), ?_⟩
  exact fun a h => (generators q y).eq_symm_apply.mpr (Subtype.ext h)

end
end GLC1.ProjectiveLine.InfLine
