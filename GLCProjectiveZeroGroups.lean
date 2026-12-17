import GLCProjectiveZeroTransport
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! The cohomology groups of this pointwise object, via the localization comparison and the two-mode contraction. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.RegularDR
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Cartier Cartier.Augmentation DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable (k : Type u) [Field k]
local notation "S" => ShortComplex.map (DeRham.total k) (forgetK k)
local notation "M" => ShortComplex.map (Rigid.modes k) (forgetK k)
local notation "A" => window S
local notation "B" => window M
local notation "E" => globalSections k
open HomologicalComplex
local notation "V" => AddCommGrp.of k

theorem modes_zero (i j : ℤ) : (B).d i j = 0 := by
  by_cases h : i + 1 = j
  · subst j
    rw [show (B).d i (i+1) = Cartier.Augmentation.diff M i from CochainComplex.of_d _ _ _ i]
    match i with
    | .ofNat 0 => exact (forgetK k).map_zero _ _
    | .ofNat 1 => exact (forgetK k).map_zero _ _
    | .ofNat (_+2) | .negSucc _ => rfl
  exact (B).shape i j h

def readModes (i : ℤ) : (B).homology i ≅ (B).X i :=
  ((B).isoHomologyπ (i-1) i (ComplexShape.prev_eq' _ (by change i-1+1=i; omega))
    (modes_zero k _ _)).symm ≪≫
  (B).iCyclesIso i (i+1) (ComplexShape.next_eq' _ rfl) (modes_zero k _ _)

abbrev group (i : ℤ) :=
  (DerivedCategory.homologyFunctor AddCommGrp.{u} i).obj (signedCocone k).pt

def compareGroup (i : ℤ) : group k i ≅ (A).homology i :=
  (DerivedCategory.homologyFunctorFactors AddCommGrp.{u} i).app A

def readGroup (i : ℤ) : group k i ≅ (B).X i :=
  compareGroup k i ≪≫ (contract k).toHomologyIso i ≪≫ readModes k i

def evaluation : group k 0 ≅ V := readGroup k 0

def residue : group k 2 ≅ V := readGroup k 2

theorem other_degrees (i : ℤ) (h : i ≠ 0) (h' : i ≠ 2) : IsZero (group k i) := by
  refine IsZero.of_iso ?_ (readGroup k i)
  match i with
  | .ofNat 0 => exact absurd rfl h
  | .ofNat 1 => exact (forgetK k).map_isZero (isZero_zero _)
  | .ofNat 2 => exact absurd rfl h'
  | .ofNat (_+3) | .negSucc _ => exact isZero_zero _

end
end GLC1.ProjectiveLine.RegularDR
