import GLCProjectiveEffectiveGlobal
import GLCProjectiveEffectiveRead
import GLCProjectiveInfCompare

/-! The constant-one pair is a section of the actual ELine for the zero potentials. Its restriction to either chart is the unit numerator. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.KUniversal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "B" => DualNumber (LaurentPolynomial k)
local notation "V" => Spec (CommRingCat.of A)
local notation "Z" => space k
local notation "M₀" => ModuleCat.of A A
local notation "M₁" => ModuleCat.of B B
local notation "j" i => Spec.map (CommRingCat.ofHom (Effective.res k i))
local notation "ι" i => chart k i

open Cartier.Direct

def base : Line k .geometric false := InfLine.trivial k .geometric false

theorem line_one (i : Side.{u}) : lineUnit (base k) i = 1 := by
  cases i
  · change step (Cech.overlapCoordinate k 0) = 1
    rw [map_zero, step_zero]
  · rfl

theorem coeff_zero (i : Side.{u}) : coeff (base k) i = 0 := by
  change part i (tiny (Cup.charts k 0)) = (0 : A)
  rw [map_zero, show tiny (0 : k[X] × k[X]) = 0 from rfl, map_zero]

section
variable {X Y S : Scheme.{u}} (i : Y ⟶ S) (q : X ⟶ Y) (l : X ⟶ S)
    (h : q ≫ i = l) {M : Y.Modules} {N : X.Modules} (a : M ⟶ (push q).obj N)
include h in
theorem bring_top (x : Sec M ⊤) (y : Sec N ⊤) (e : a.val.app (op ⊤) x = y) :
    (bring i q l h a).val.app (op ⊤) x = y := by
  subst l
  exact e
end

theorem boundary_one (i : Side.{u}) :
    (boundary k (lineUnit (base k)) i).val.app (op ⊤) (baseSection (k := k)) =
      numerator M₁ ⊤ (1 : B) := by
  refine bring_top (chart k i) (j i) (common k) (route k i)
    (edge (Effective.res k i) (lineUnit (base k) i)) (baseSection (k := k)) _ ?_
  rw [baseSection, edge_num, map_one, line_one, Units.val_one, mul_one]

local notation "r" => boundary k (lineUnit (base k))

theorem top_pair : ∃ x : Sec (sectionsLine (base k)) ⊤, ∀ i,
    (pr r i).val.app (op ⊤) x = baseSection (k := k) := by
  obtain ⟨x,⟨a,b⟩⟩ := ((Equalizer.lift_on_open _ _ (pb r) ⊤ (baseSection (k := k))
    (baseSection (k := k))).mpr
    ((boundary_one k Side.zero).trans (boundary_one k Side.infinity).symm)).exists
  exact ⟨x,fun i => by cases i; exact a; exact b⟩

def unitSection (U : (Z).Opens) : Sec (sectionsLine (base k)) U :=
  (sectionsLine (base k)).val.map (homOfLE (show U ≤ ⊤ from le_top)).op (top_pair k).choose

theorem unit_read (U : (Z).Opens) (i : Side.{u}) :
    (pr r i).val.app (op U) (unitSection k U) =
      numerator M₀ (chart k i ⁻¹ᵁ U) 1 := by
  unfold unitSection sectionsLine glued
  rw [PresheafOfModules.naturality_apply, (top_pair k).choose_spec]
  rfl

end
end GLC1.ProjectiveLine.KUniversal
