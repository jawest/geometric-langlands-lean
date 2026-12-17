import GLCTorusEvenProduct
import GLCTorusYoneda

/-! # Orientation shared by the polynomial generator and the Yoneda comparison -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

open GLCTorusAtlas
variable [CharZero k]

def orientLinear (n : ℕ) : k ≃ₗ[k] k :=
  { orient k n with
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := fun a b => mul_left_comm _ a b }

def scalar (n : ℕ) : H k n ≃ₗ[k] k := (laurentCoord k n).trans (orientLinear k n)

theorem scalar_formula (x : H k n) :
    scalar k n x = orientation k n * laurentCoord k n x := rfl

theorem scalar_mul (x : H k m) (y : H k n) :
    scalar k (m+n) (evenProduct k x y) = scalar k m x * scalar k n y := by
  rw [even_formula, scalar_formula, scalar_formula, scalar_formula, cup,
    LinearEquiv.apply_symm_apply, orientation_add]
  have e : (-1 : k)^(m*n) * (-1 : k)^(m*n) = 1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1 : k)^(m*n) * (-1 : k)^(m*n)) *
        (orientation k m * laurentCoord k m x * (orientation k n * laurentCoord k n y)) := by ring
    _ = _ := by rw [e, one_mul]

theorem scalar_fundamental (n : ℕ) : scalar k n (fundamental k n) = orientation k n := by
  rw [scalar_formula, fundamental, classOf, LinearEquiv.apply_symm_apply, coeff, volume_basis, mul_one]

def yoneda (n : ℕ) : H k n ≃ GLCSpectral.H k (2*n) :=
  (scalar k n).toEquiv.trans (GLCSpectral.yonedaCoord k n).symm

theorem yoneda_value (x : H k n) :
    GLCSpectral.yonedaCoord k n (yoneda k n x) = scalar k n x :=
  (GLCSpectral.yonedaCoord k n).apply_symm_apply _

theorem yoneda_class (ω : Form k n n) :
    yoneda k n (classOf k ω) = toYoneda ω := by
  apply (GLCSpectral.yonedaCoord k n).injective
  rw [yoneda_value, scalar_formula, classOf, LinearEquiv.apply_symm_apply, toYoneda_coord]

theorem yoneda_product (x : H k m) (y : H k n) :
    yoneda k (m+n) (evenProduct k x y) =
      GLCSpectral.yonedaMul m n (yoneda k m x) (yoneda k n y) := by
  apply (GLCSpectral.yonedaCoord k (m+n)).injective
  rw [GLCSpectral.yonedaMul_coord, yoneda_value, yoneda_value, yoneda_value, scalar_mul]

end
end GLCTorusAW
