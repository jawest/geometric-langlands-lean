import GLCProjectiveRigidKernel
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-! The chain test with coefficient k in cohomological degree m and a further tangent shift [1]. No identification with a stack tangent complex is assumed. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Rigid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Polynomial TwoChart DeRham Cech Sections
variable (k : Type u) [Field k]
local notation "δ₀" => sectionDifference k 0
local notation "δ₁" => sectionDifference k (-2)
open scoped ZeroObject
open Cartier.Augmentation
local notation "V" => ModuleCat.of k k
local notation "Z" => nullModule k
open HomologicalComplex CochainComplex.ShiftSequence
local notation "K" => window (based k)
local notation "R" => window (topLine k)

theorem line_d (i j : ℤ) : (R).d i j = 0 := by
  by_cases h : i + 1 = j
  · subst j
    rw [show (R).d i (i+1) = Cartier.Augmentation.diff (topLine k) i from
      CochainComplex.of_d _ _ _ i]
    match i with
    | .ofNat 0 | .ofNat 1 | .ofNat (_+2) | .negSucc _ => rfl
  exact (R).shape i j h

def readLine (j : ℤ) : (R).homology j ≅ (R).X j :=
  ((R).isoHomologyπ (j-1) j (ComplexShape.prev_eq' _ (by change j-1+1=j; omega))
    (line_d k _ _)).symm ≪≫
  (R).iCyclesIso j (j+1) (ComplexShape.next_eq' _ rfl) (line_d k _ _)

def coefficients (m : ℤ) : CochainComplex (ModuleCat.{u} k) ℤ := K⟦1-m⟧

def separateShifts (m : ℤ) : coefficients k m ≅ (K⟦-m⟧)⟦(1 : ℤ)⟧ :=
  (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) (-m) 1 (1-m) (by omega)).app K

def move (m i j : ℤ) (e : 1-m+i=j) :
    (coefficients k m).homology i ≅ (K).homology j :=
  (shiftIso (ModuleCat.{u} k) (1-m) i j e).app K

def testIso (m i j : ℤ) (e : 1-m+i=j) :
    (coefficients k m).homology i ≅ (R).X j :=
  move k m i j e ≪≫ (reduced k).toHomologyIso j ≪≫ readLine k j

theorem off_line (j : ℤ) (h : j ≠ 2) : IsZero ((R).X j) := by
  match j with
  | .ofNat 0 | .ofNat 1 | .ofNat (_+3) | .negSucc _ => exact isZero_zero _
  | .ofNat 2 => exact absurd rfl h

theorem vanishes (m i : ℤ) (h : i ≠ 1+m) : IsZero ((coefficients k m).homology i) :=
  (off_line k (1-m+i) (by omega)).of_iso (testIso k m i _ rfl)

def survives (m : ℤ) : (coefficients k m).homology (1+m) ≅ V :=
  testIso k m (1+m) 2 (by omega)

theorem ordinary : IsZero ((coefficients k 0).homology 0) := vanishes k 0 0 (by decide)

def obstruction : (coefficients k 0).homology 1 ≅ V := testIso k 0 1 2 (by decide)

def shifted : (coefficients k (-1)).homology 0 ≅ V := testIso k (-1) 0 2 (by decide)

end
end GLC1.ProjectiveLine.Rigid
