import GLCTorusOrientation
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Equiv.TransferInstance

/-! # The finite direct sum of the even groups, with X of total degree two -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

open scoped Polynomial
open GLCTorusAtlas
open Classical
variable [CharZero k]

/-- All odd groups vanish by `laurent_odd_zero`. Keep the actual even homology objects. -/
abbrev Classes := Π₀ i, H k i

def polynomial : Classes k ≃ₗ[k] k[X] :=
  (DFinsupp.mapRange.linearEquiv (scalar k)).trans
    ((finsuppLequivDFinsupp k).symm.trans (Polynomial.toFinsuppIsoLinear k).symm)

theorem polynomial_single (x : H k n) :
    polynomial k (DFinsupp.single n x) = Polynomial.monomial n (scalar k n x) := by
  simp only [polynomial, LinearEquiv.trans_apply, DFinsupp.mapRange.linearEquiv_apply,
    DFinsupp.mapRange_single, finsuppLequivDFinsupp_symm_apply, DFinsupp.toFinsupp_single]
  rfl

/-- Separate type for transporting the polynomial ring operations. The
agreement with the independently defined cocycle product is proved below. -/
def Graded := Classes k

def coordinates : Graded k ≃ k[X] := (polynomial k).toEquiv

instance gradedRing : CommRing (Graded k) := (coordinates k).commRing
instance gradedAlgebra : Algebra k (Graded k) := (coordinates k).algebra k

def presentation : Graded k ≃ₐ[k] k[X] := (coordinates k).algEquiv k

def pack (x : Classes k) : Graded k := x

theorem pack_add (x y : Classes k) : pack k (x+y) = pack k x + pack k y := by
  apply (presentation k).injective
  rw [map_add]
  exact (polynomial k).map_add x y

theorem presentation_smul (a : k) (x : Graded k) :
    presentation k (a • x) = a • presentation k x := (presentation k).toLinearEquiv.map_smul _ _

theorem pack_smul (a : k) (x : Classes k) : pack k (a • x) = a • pack k x := by
  apply (presentation k).injective
  rw [presentation_smul]
  exact (polynomial k).map_smul a x

def homogeneous (x : H k n) : Graded k := pack k (DFinsupp.single n x)

theorem presentation_homogeneous (x : H k n) :
    presentation k (homogeneous k x) = Polynomial.monomial n (scalar k n x) :=
  polynomial_single k x

theorem homogeneous_mul (x : H k m) (y : H k n) :
    homogeneous k x * homogeneous k y = homogeneous k (evenProduct k x y) := by
  apply (presentation k).injective
  rw [map_mul, presentation_homogeneous, presentation_homogeneous, presentation_homogeneous,
    Polynomial.monomial_mul_monomial, scalar_mul]

theorem homogeneous_cocycles (x : Z k (2*m)) (y : Z k (2*n)) :
    homogeneous k (cl k x) * homogeneous k (cl k y) =
      homogeneous k (regrade k (Nat.mul_add 2 m n).symm (cl k (cycleProduct k x y))) := by
  rw [homogeneous_mul, evenProduct, product_cl]

theorem generator : presentation k (homogeneous k (fundamental k 1)) = Polynomial.X := by
  rw [presentation_homogeneous, scalar_fundamental]
  simp [orientation, Polynomial.monomial_one_one_eq_X]

theorem unit_class : homogeneous k (fundamental k 0) = 1 := by
  apply (presentation k).injective
  rw [presentation_homogeneous, scalar_fundamental, orientation, Polynomial.monomial_zero_one,
    map_one]

theorem generator_power (n : ℕ) : homogeneous k (fundamental k 1)^n =
    orientation k n • homogeneous k (fundamental k n) := by
  apply (presentation k).injective
  rw [map_pow, generator, presentation_smul, presentation_homogeneous, scalar_fundamental,
    ← map_smul, smul_eq_mul, orientation_sq, Polynomial.monomial_one_right_eq_X_pow]

end
end GLCTorusAW
