import GLCProjectiveWeightNatural
import GLCProjectiveWeightModes

/-! The same coefficient maps commute with the cup product, inclusion, projection and homotopy on total cochains. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial
open LaurentPolynomial (T invert)
variable {R : Type u} {S : Type v} {U : Type w} [CommRing R] [CommRing S] [CommRing U]
variable (φ : R →+* S)
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

def extend (x : Total R) : Total S := (base₀ φ x.1, base₁ φ x.2.1, base₂ φ x.2.2)

def coefficients (x : TrivSqZeroExt R R) : TrivSqZeroExt S S := (φ x.fst,φ x.snd)

theorem extend_include (a : TrivSqZeroExt R R) :
    extend φ (includeModes R a) = includeModes S (coefficients φ a) :=
  Prod.ext (change_diagonal φ a.fst) (Prod.ext (map_zero (base₁ φ)) (change_pole φ a.snd))

theorem extend_project (x : Total R) :
    project S (extend φ x) = coefficients φ (project R x) :=
  TrivSqZeroExt.ext (change_anchor φ x.1) (change_res φ x.2.2)

theorem extend_d (x : Total R) :
    differential S (extend φ x) = extend φ (differential R x) :=
  Prod.ext (map_zero (base₀ φ)).symm (Prod.ext (change_d₀ φ x.1) (change_d₁ φ x.2.1))

theorem extend_lower (x : Total R) : lower S (extend φ x) = extend φ (lower R x) :=
  Prod.ext (change_h₁ φ x.2.1) (Prod.ext (change_h₂ φ x.2.2) (map_zero (base₂ φ)).symm)

theorem extend_mul (x y : Total R) :
    extend φ (multiply R x y) = multiply S (extend φ x) (extend φ y) := by
  have l (p : P) : laurent φ (left R p) = left S (base₀ φ p) := change_chart φ p.1
  have r (p : P) : laurent φ (right R p) = right S (base₀ φ p) :=
    (change_invert φ p.2.toLaurent).trans (congrArg invert (change_chart φ p.2))
  have m (a b : P) : base₀ φ (a*b) = base₀ φ a * base₀ φ b :=
    Prod.ext (Polynomial.map_mul _) (Polynomial.map_mul _)
  simp only [extend, multiply, base_mid, map_add, m, base_top, map_mul, map_sub, l, r, change_T]

end
end GLC1.ProjectiveLine.Weight
