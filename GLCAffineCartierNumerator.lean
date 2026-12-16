import GLCAffineCartierIntersection
import Mathlib.RingTheory.LocalProperties.Submodule

/-! Global tilde numerators detect equality, including the Laurent pole example. -/

open CategoryTheory Opposite AlgebraicGeometry Polynomial GLCAffineOperator
open GLCAffineTildeHomUnique GLCSchemeModulePullback GLCSchemeModuleComposition
namespace GLCAffineCartier.Geometry
open Punctured TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

theorem numerator_injective {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    Function.Injective (numerator M ⊤) := by
  intro x y h
  refine Module.eq_of_localization_maximal (R := R) (M := M) (fun P _ => LocalizedModule P.primeCompl M)
    (fun P _ => LocalizedModule.mkLinearMap P.primeCompl M) x y ?_
  intro P hP
  exact congrArg (fun s : (ModuleCat.tilde M).val.obj (op ⊤) =>
    s.val ⟨⟨P, hP.isPrime⟩, trivial⟩) h

variable (k : Type u) [Field k]
local notation "B" => AwayX k
local notation "v" => IsLocalization.Away.invSelf (S := AwayX k) (X : k[X])
local notation "Sₓ" => Submonoid.powers (X : k[X])

theorem free_value (x : k[X]) : chartValue (freeChart k) x = algebraMap k[X] B x :=
  IsLocalizedModule.iso_mk_one Sₓ (Algebra.linearMap k[X] B) x

theorem pole_value :
    reverseChange (poleLine k) (chartValue (freeChart k) (1 : k[X])) = v := by
  rw [free_value]
  change v * inversion k (algebraMap k[X] B 1) = v
  rw [map_one, map_one, mul_one]

theorem pole_nonzero : v ≠ 0 := by
  intro h
  have hu := IsLocalization.Away.mul_invSelf (S := B) (X : k[X])
  rw [h, mul_zero] at hu
  apply (zero_ne_one : (0 : k[X]) ≠ 1)
  apply IsLocalization.injective B
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero : (X : k[X]) ≠ 0))
  rwa [map_zero, map_one]

end
end GLCAffineCartier.Geometry
