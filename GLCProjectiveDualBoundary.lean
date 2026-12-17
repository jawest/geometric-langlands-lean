import GLCProjectiveDualOverlap
import GLCProjectiveDualSheaf

/-! The transition on associated relative Kähler modules sends a numerator to its actual Kähler pullback times the line transition. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.DualForms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KaehlerDifferential
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))
local notation "M" => ModuleCat.of A (Ω[A⁄K])
local notation "N" => ModuleCat.of B (Ω[B⁄K])
local notation "O₀" => ModuleCat.of A A
local notation "O₁" => ModuleCat.of B B
local notation "V" => Spec (CommRingCat.of A)
local notation "W" => Spec (CommRingCat.of B)

variable {k} {b : Bool} (x : Line k .geometric b)

def kEdge (i : Side.{u}) : tilde M ⟶ (push (j i)).obj (tilde N) :=
  transferEdge («M» := M) («N» := N) (res k i) (formUnit x i)
    (chartFrame k i) (overlapFrame k)

theorem kEdge_num (i : Side.{u}) (w : Ω[A⁄K]) :
    (kEdge x i).val.app (op ⊤) (numerator M ⊤ w) =
      numerator N ⊤ ((lineUnit x i).val • pullK (restrictAlg k i) w) := by
  refine (transfer_num («M» := M) («N» := N) (res k i) (formUnit x i)
    (chartFrame k i) (overlapFrame k) w).trans ?_
  exact congrArg (numerator N ⊤) (twisted_pull x i w)

end
end GLC1.ProjectiveLine.DualForms
