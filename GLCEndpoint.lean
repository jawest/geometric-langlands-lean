import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Ordinary categorical endpoint

Given a left adjoint to the candidate Langlands functor, an invertible
unit and conservativity of the candidate suffice. This module neither
constructs that adjunction nor proves the geometric hypotheses.
-/

open CategoryTheory
set_option warningAsError true

universe vS vA uS uA

namespace GLCEndpoint

variable {S : Type uS} [Category.{vS} S]
variable {A : Type uA} [Category.{vA} A]
variable {L : S ⥤ A} {R : A ⥤ S}

/-- Applying a conservative right adjoint to the counit gives the inverse
of the unit at the image object, by the right triangle identity. -/
theorem counit_isIso_of_unit (adj : L ⊣ R) [R.ReflectsIsomorphisms]
    [∀ X, IsIso (adj.unit.app X)] (Y : A) : IsIso (adj.counit.app Y) := by
  letI : IsIso (R.map (adj.counit.app Y)) :=
    isIso_of_hom_comp_eq_id _ (adj.right_triangle_components Y)
  exact isIso_of_reflects_iso (adj.counit.app Y) R

/-- The supplied adjunction upgrades to an equivalence, without a
monadicity hypothesis at this final categorical step. -/
noncomputable def equivalenceOfUnit (adj : L ⊣ R) [R.ReflectsIsomorphisms]
    [∀ X, IsIso (adj.unit.app X)] : S ≌ A := by
  letI : ∀ Y, IsIso (adj.counit.app Y) := counit_isIso_of_unit adj
  exact adj.toEquivalence

/-- The equivalence in the automorphic-to-spectral direction has the
original right adjoint as its forward functor. -/
noncomputable def spectralEquivalence (adj : L ⊣ R) [R.ReflectsIsomorphisms]
    [∀ X, IsIso (adj.unit.app X)] : A ≌ S :=
  (equivalenceOfUnit adj).symm

example (adj : L ⊣ R) [R.ReflectsIsomorphisms]
    [∀ X, IsIso (adj.unit.app X)] : (spectralEquivalence adj).functor = R := rfl

end GLCEndpoint
