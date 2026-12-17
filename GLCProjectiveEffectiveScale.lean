import GLCProjectiveEffectiveCovariance

/-! Multiplication on the affine tilde line and its all-open compatibility with horizontal maps. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)

open RegularDR
variable {R S : Type u} [CommRing R] [CommRing S]
local notation "M₀" => ModuleCat.of R R
local notation "N₀" => ModuleCat.of S S

def scale (a : R) : tilde M₀ ⟶ tilde M₀ :=
  Frame.arrow (U := ordinary R) (V := ordinary R) (LinearMap.mul R R a)

theorem scale_num (a m : R) : (scale a).val.app (op ⊤) (numerator M₀ ⊤ m) =
    numerator M₀ ⊤ (a*m) :=
  Frame.arrow_section (U := ordinary R) (V := ordinary R) (LinearMap.mul R R a) m

theorem scale_one : scale (1 : R) = 𝟙 _ := by
  apply hom_ext_of_numerator M₀
  intro m
  rw [scale_num, one_mul]
  rfl

theorem scale_mul (a b : R) : scale (a*b) = scale b ≫ scale a := by
  apply hom_ext_of_numerator M₀
  intro m
  change (scale (a*b)).val.app (op ⊤) _ =
    (scale a).val.app (op ⊤) ((scale b).val.app (op ⊤) (numerator M₀ ⊤ m))
  rw [scale_num, scale_num, scale_num, mul_assoc]

theorem scale_square (φ : R →+* S) (t v : Sˣ) (a : R) (b : S)
    (h : v.val * φ a = b * t.val) :
    scale a ≫ edge φ v = edge φ t ≫ (push (Spec.map (CommRingCat.ofHom φ))).map (scale b) := by
  apply hom_ext_of_numerator M₀
  intro m
  change (edge φ v).val.app (op ⊤) ((scale a).val.app (op ⊤) (numerator M₀ ⊤ m)) =
    (scale b).val.app (op ⊤) ((edge φ t).val.app (op ⊤) (numerator M₀ ⊤ m))
  rw [scale_num, edge_num, edge_num, scale_num, map_mul, ← mul_assoc, h, mul_assoc]

variable {K : Type u} [Field K] [Algebra K R]

theorem scale_op (d : Derivation K R R) (c e a : R)
    (h : ∀ m, d (a*m) + e*(a*m) = a*(d m + c*m))
    (U : (Spec (.of R)).Opens) (s : Sec (tilde M₀) U) :
    (scale a).val.app (op U) ((localOp d c).app U s) =
      (localOp d e).app U ((scale a).val.app (op U) s) := by
  have m (x : R) : (scale a).val.app (op ⊤) ((localOp d c).app ⊤ (numerator M₀ ⊤ x)) =
      (localOp d e).app ⊤ ((scale a).val.app (op ⊤) (numerator M₀ ⊤ x)) := by
    rw [local_num, scale_num, scale_num, local_num, h]
  exact @numerator_square R _ M₀ (localOp d c) (tilde M₀) (localOp d e) (scale a) (scale a)
    (Effective.order d c) (Effective.order d e) m U s

end
end GLC1.ProjectiveLine.Effective
