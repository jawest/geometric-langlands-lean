import GLCAffineCartierTensorLine
import GLCProjectiveLineFormGluing

/-!
# Compare the Laurent Jacobian with the reverse twist transition

After the overlap isomorphism the reverse transition is X². Negating
the infinity frame converts this to the dY coefficient of dX.
-/

open CategoryTheory Opposite AlgebraicGeometry Polynomial GLCAffineOperator
open GLCSchemeModulePullback GLCSchemeModuleScalar
open GLC1.ProjectiveLine.TwoChart (Side)
namespace GLCAffineCartier.Signed
open Forms Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

variable (k : Type u) [Field k]
local notation "B" => AwayX k
local notation "W" => Spec (CommRingCat.of (AwayX k))
local notation "p₀" => GLC1.ProjectiveLine.Twist.projection k Side.zero

theorem power_two :
    GLC1.ProjectiveLine.Twist.power k 2 =
      (p₀).appTop ((Scheme.ΓSpecIso (.of k[X])).inv (X ^ 2)) := by
  apply (GLC1.ProjectiveLine.Twist.coeff k).injective
  rw [GLC1.ProjectiveLine.Twist.power, RingEquiv.apply_symm_apply,
    GLC1.ProjectiveLine.Forms.projection_coordinate]
  change LaurentPolynomial.T 2 = (X ^ 2 : k[X]).toLaurent
  rw [map_pow, toLaurent_X, LaurentPolynomial.T_pow]
  rfl

theorem sign_on_overlap :
    (openIso k).hom.appTop (GLC1.ProjectiveLine.Twist.power k 2) =
      -(Scheme.ΓSpecIso (.of B)).inv (Regular.factor k) := by
  rw [power_two]
  change CategoryTheory.ConcreteCategory.hom
    ((p₀).appTop ≫ (openIso k).hom.appTop) ((Scheme.ΓSpecIso (.of k[X])).inv (X ^ 2)) = _
  rw [← Scheme.comp_appTop, zero_projection, Regular.factor, map_neg, map_neg, neg_neg]
  exact (CategoryTheory.congr_fun (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap k[X] B))) (X ^ 2)).symm

theorem jacobian :
    (changeFrame k).hom =
      - scalar ((openIso k).hom.appTop (GLC1.ProjectiveLine.Twist.power k 2)) := by
  rw [sign_on_overlap]
  apply ((functions W).unitHomEquiv.trans (sectionsTop _)).injective
  change (changeFrame k).hom.val.app (op (⊤ : (W).Opens)) (1 : Γ(W, ⊤)) =
    -((scalar (-(Scheme.ΓSpecIso (.of B)).inv (Regular.factor k))).val.app
      (op (⊤ : (W).Opens)) (1 : Γ(W, ⊤)))
  rw [scalar_atOne, neg_neg]
  change reg k ⊤ (Regular.factor k) * 1 = _
  rw [mul_one]
  rfl

end
end GLCAffineCartier.Signed
