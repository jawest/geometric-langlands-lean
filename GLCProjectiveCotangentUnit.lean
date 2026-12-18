import GLCProjectiveCubicExample
import GLCProjectiveKUnivUnit
import GLCProjectiveKUnivScalar

/-! The glued unit for the zero connection restricts to the section 1 on each chart. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Cotangent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
variable (k : Type u) [Field k]
local notation "R" => Base k
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)
local notation "Z" => space (Base k)
local notation "M₀" => ModuleCat.of A A
local notation "M₁" => ModuleCat.of B B
local notation "L₀" => glued (line (1 : Bˣ))

open Effective (pr pb)
local notation "j" i => Spec.map (CommRingCat.ofHom (Cubic.res R i))

theorem boundary_one (i : Side.{u}) :
    (boundary (line (1 : Bˣ)) i).val.app (op ⊤) (numerator M₀ ⊤ (1 : A)) =
      numerator M₁ ⊤ (1 : B) := by
  refine KUniversal.bring_top (chart (Base k) i) (j i) (common R) (route R i)
    (Effective.edge (Cubic.res R i) (line (1 : Bˣ) i)) (numerator M₀ ⊤ (1 : A)) _ ?_
  rw [Effective.edge_num, map_one, show line (1 : Bˣ) i = 1 by cases i <;> rfl, Units.val_one, mul_one]

local notation "r" => boundary (line (1 : Bˣ))

theorem top_pair : ∃ x : Sec (L₀) ⊤, ∀ i,
    (pr r i).val.app (op ⊤) x = numerator M₀ ⊤ (1 : A) := by
  obtain ⟨x,⟨a,b⟩⟩ := ((Equalizer.lift_on_open _ _ (pb r) ⊤ (numerator M₀ ⊤ (1 : A))
    (numerator M₀ ⊤ (1 : A))).mpr
    ((boundary_one k Side.zero).trans (boundary_one k Side.infinity).symm)).exists
  exact ⟨x,fun i => by cases i; exact a; exact b⟩

def unitSection (U : (Z).Opens) : Sec (L₀) U :=
  (L₀).val.map (homOfLE (show U ≤ ⊤ from le_top)).op (top_pair k).choose

theorem unit_read (U : (Z).Opens) (i : Side.{u}) :
    (pr r i).val.app (op U) (unitSection k U) =
      numerator M₀ (chart (Base k) i ⁻¹ᵁ U) 1 := by
  unfold unitSection glued
  rw [PresheafOfModules.naturality_apply, (top_pair k).choose_spec]
  rfl

end
end GLC1.ProjectiveLine.Cotangent
