import GLCAffineCartierPairs
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-!
# An inverted line with a pole in the transition

Take the same free module on each chart. In the receiving coordinate
the transition is m(X) ↦ X⁻¹ m(X⁻¹). On the Cartier pullback the local
horizontal frame therefore acquires the factor X⁻ᵖ.
-/

open CategoryTheory Polynomial GLCAffineOperator
namespace GLCAffineCartier.TwoChart
open Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

variable (k : Type u) [Field k]
local notation "B" => AwayX k
local notation "Sₓ" => Submonoid.powers (X : k[X])
local notation "j" => algebraMap k[X] (AwayX k)
local notation "u₀" => IsLocalization.Away.invSelf (S := AwayX k) (X : k[X])
local notation "σ" => inversion k

def freeChart : Chart (baseOpen k) where
  affine := ModuleCat.of k[X] k[X]
  overlap := baseLaurent k
  frame := (downstairs k).isoMk
    (IsLocalizedModule.iso Sₓ (Algebra.linearMap k[X] B)).symm.toModuleIso

def poleChange : Change (baseLaurent k) (baseLaurent k) where
  hom := {
    toFun := fun x => u₀ * σ x
    map_zero' := by change u₀ * σ 0 = (0 : B); rw [map_zero, mul_zero]
    map_add' := by
      intro x y
      change u₀ * σ ((show B from x) + (show B from y)) = u₀ * σ x + u₀ * σ y
      rw [map_add, mul_add] }
  scalar a x := by
    change u₀ * σ (a • (show B from x)) = act (baseLaurent k).property (σ (j a)) (u₀ * σ x)
    rw [Algebra.smul_def, map_mul, mul_left_comm]
    exact (act_regular k _ _ _).symm

theorem pole_involutive : Function.Involutive (poleChange k).hom := by
  intro x
  change u₀ * σ (u₀ * σ x) = (show B from x)
  rw [map_mul, inversion_invX, inversion_involutive, ← mul_assoc, mul_comm u₀,
    IsLocalization.Away.mul_invSelf, one_mul]

def poleLine : Modules k where
  zero := freeChart k
  infinity := freeChart k
  forward := poleChange k
  backward := poleChange k
  left := pole_involutive k
  right := pole_involutive k

variable (p : ℕ) [CharP k p] [NeZero p]
local notation "E" => matchingEquivalence k p
local notation "G" => CategoryTheory.Equivalence.functor (onOpen k p)

/-- The transition of the actual image of the matching pair. -/
def lineTransition : DifferentialChange ((G).obj (baseLaurent k)) ((G).obj (baseLaurent k)) :=
  ((E).functor.obj (poleLine k)).forward

theorem pole_frame :
    (lineTransition k p).hom (unitValue p (baseLaurent k) (1 : B)) =
      act ((G).obj (baseLaurent k)).property (u₀ ^ p) (unitValue p (baseLaurent k) (1 : B)) := by
  refine (unit_square p (poleChange k) (1 : B)).trans ?_
  rw [← substitute_inverse, ← unit_scalar]
  apply congrArg (unitValue p (baseLaurent k))
  change u₀ * σ 1 = act (baseLaurent k).property u₀ (1 : B)
  rw [map_one]
  exact (act_regular k _ _ _).symm

theorem pole_frame_horizontal :
    ((G).obj (baseLaurent k)).obj.conn.op
      ((lineTransition k p).hom (unitValue p (baseLaurent k) (1 : B))) = 0 :=
  change_horizontal (lineTransition k p) (unit_horizontal p (baseLaurent k) (1 : B))

theorem pole_frame_ne_zero :
    (lineTransition k p).hom (unitValue p (baseLaurent k) (1 : B)) ≠ 0 := by
  intro h
  have hl := ((E).functor.obj (poleLine k)).left
  have hz : unitValue p (baseLaurent k) (1 : B) = 0 :=
    hl.injective (h.trans (map_zero (lineTransition k p).hom).symm)
  let a := (downstairs k).ι.map ((onOpen k p).unit.app (baseLaurent k))
  have ha : a (1 : B) = a 0 := by
    rw [map_zero]
    exact Subtype.ext hz
  have h10 : (1 : B) = 0 := (ConcreteCategory.bijective_of_isIso a).1 ha
  apply (one_ne_zero : (1 : k[X]) ≠ 0)
  apply IsLocalization.injective B
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero : (X : k[X]) ≠ 0))
  rwa [map_one, map_zero]

end
end GLCAffineCartier.TwoChart
