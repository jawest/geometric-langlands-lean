import GLCFirstQuadrantCoordinates
import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-! The actual Mathlib flip isomorphism for the first-quadrant cochain total. -/
open CategoryTheory
namespace GLCFirstQuadrantTotalFlip
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns

/-- The signed swap of nonnegative cochain degrees is (-1)^(p q). -/
instance upNatSymmetry : TotalComplexShapeSymmetry up up up where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ)^(p*q)
  σ_ε₁ := by
    rintro p _ rfl q
    change (-1 : ℤˣ)^(p*q) * 1 = (-1 : ℤˣ)^q * (-1 : ℤˣ)^((p+1)*q)
    rw [Nat.add_mul, Nat.one_mul, pow_add, mul_one, mul_left_comm,
      Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    change (-1 : ℤˣ)^(p*q) * (-1 : ℤˣ)^p = 1 * (-1 : ℤˣ)^(p*(q+1))
    rw [Nat.mul_add, Nat.mul_one, pow_add, one_mul]

instance upNatSymmetrySymmetry : TotalComplexShapeSymmetrySymmetry up up up where
  σ_symm p q := by
    change (-1 : ℤˣ)^(q*p) = (-1 : ℤˣ)^(p*q)
    rw [Nat.mul_comm q p]

variable {A : Type u} [CommRing A]
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)

/-- Use the pinned Mathlib total flip isomorphism, not a newly defined total. -/
abbrev flipIso : K.flip.total up ≅ K.total up := K.totalFlipIso up

/-- Every flipped summand picks up the Koszul interchange sign. -/
theorem flip_read (p q n : ℕ) (h : q+p=n) :
    K.flip.ιTotal up q p n h ≫ (flipIso K).hom.f n =
      (-1 : ℤˣ)^(p*q) • K.ιTotal up p q n (by change p+q=n; omega) :=
  HomologicalComplex₂.ιTotal_totalFlipIso_f_hom K up p q n h

end
end GLCFirstQuadrantTotalFlip
