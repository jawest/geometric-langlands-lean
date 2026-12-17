import GLCStageLocalization
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-! # A graded basis presents the zero-differential complex as a filtered union -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "Ch" => SquareTotal.Ch k
local notation "c" => ComplexShape.up ℤ
local notation "M" => Mod k
local notation "q" => HomotopyCategory.quotient M c
local notation "Q" => DerivedCategory.Q (C := M)
local notation "Qh" => DerivedCategory.Qh (C := M)
variable {I : ℤ → Type u} {V : ℤ → ModuleCat.{u} k} (B : ∀ i, Basis (I i) k (V i))

abbrev term (k : Type u) [Field k] (j : Sigma I) := fieldTerm k j.1

abbrev pieces (k : Type u) [Field k] (I : ℤ → Type u) :=
  diagram (term (I := I) k)

abbrev basisCocone : Cocone (pieces k I) := union (fieldBasisCofan B)

def basisColimit : IsColimit (basisCocone B) :=
  unionColimit (fieldBasisCofanIsColimit B)

theorem generator (s : Finset (Sigma I)) (j : s) :
    leg (term k) s j ≫ (basisCocone B).ι.app s = fieldBasisLeg B j.val :=
  include_leg (fieldBasisCofan B) s j

theorem inclusion (s : Finset (Sigma I)) :
    Mono ((basisCocone B).ι.app s) :=
  mono _ (fieldBasisCofanIsColimit B) s

include B in
theorem pieces_mono {s t : Finset (Sigma I)} (i : s ⟶ t) :
    Mono ((pieces k I).map i) :=
  transition_mono (fieldBasisCofanIsColimit B) i

def degreeColimit (n : ℤ) :
    IsColimit ((eval M c n).mapCocone (basisCocone B)) :=
  isColimitOfPreserves _ (basisColimit B)

theorem exhaust (n : ℤ) (x : V n) :
    ∃ s : Finset (Sigma I), ∃ y : ((pieces k I).obj s).X n,
      (((basisCocone B).ι.app s).f n).hom y = x := by
  letI := filtered (Sigma I)
  exact Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget M) (degreeColimit B n)) x

variable (k I) in
theorem perfect (s : Finset (Sigma I)) :
    PerfectNerve.Good ((pieces k I).obj s) := by
  letI := localization k
  letI : PreservesColimitsOfShape (Discrete ↥s) Q := derivedQ_preservesCoproducts
  apply (PerfectNerve.derived _).mpr
  exact fieldFiniteCofan_perfect (fun j : s => j.val.1)
    (image Q (Cofan.mk _ (leg (term k) s)))
    (imageColimit Q (coproductIsCoproduct (family (term k) s)))

theorem eventual_chain {A : CochainComplex (ModuleCat.{u} k) ℤ} {s t : Finset (Sigma I)}
    (f : A ⟶ (pieces k I).obj s) (g : A ⟶ (pieces k I).obj t) :
    f ≫ (basisCocone B).ι.app s = g ≫ (basisCocone B).ι.app t ↔
      f ≫ (pieces k I).map (left s t) = g ≫ (pieces k I).map (right s t) :=
  eventual (𝟭 _) (fieldBasisCofanIsColimit B) f g

end GLCFoundations.FieldStages
