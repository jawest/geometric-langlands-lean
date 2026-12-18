import Mathlib.Algebra.Homology.ShortComplex.Preadditive
import GLCSpencerFree

/-! The signed Spencer complex over a square-zero parameter in degree −1 and its elementary automorphisms. -/

namespace GLCSpencer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

open CategoryTheory
variable {R : Type u} [Ring R] (D : R)

/-- In degrees −2, −1, 0 use εe₁, (e₁, εe₀), e₀.
The coefficient ε is on the left and has degree −1. -/
def bottom : R →ₗ[R] R × R := (LinearMap.inr R R R).comp (-rightD D)

def top : R × R →ₗ[R] R := (rightD D).comp (LinearMap.fst R R R)

theorem bottom_apply (x : R) : bottom D x = (0,-(x * D)) := rfl
theorem top_apply (x : R × R) : top D x = x.1 * D := rfl

def thick := ShortComplex.moduleCatMk (bottom D) (top D) (by
  apply LinearMap.ext
  intro x
  exact zero_mul D)

def eps0 (R : Type u) [Ring R] : R →ₗ[R] R × R := LinearMap.inr R R R
def eps1 (R : Type u) [Ring R] : R × R →ₗ[R] R := LinearMap.fst R R R

theorem eps_square (x : R) : eps1 R (eps0 R x) = 0 := rfl

theorem eps_top (x : R) : top D (eps0 R x) = 0 := zero_mul D
theorem eps_bottom (x : R) : eps1 R (bottom D x) = 0 := rfl

theorem eps_signed (x : R × R) :
    bottom D (eps1 R x) = -eps0 R (top D x) := Prod.ext (neg_zero.symm) rfl

/-- The correction is specified by e₁ ↦ ε H e₀. -/
def correction (H : R) : thick D ⟶ thick D where
  τ₁ := 0
  τ₂ := ModuleCat.ofHom ((eps0 R).comp ((rightD H).comp (eps1 R)))
  τ₃ := 0
  comm₁₂ := by
    rw [Limits.zero_comp]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => Prod.ext rfl (zero_mul H).symm
  comm₂₃ := by
    rw [Limits.comp_zero]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => zero_mul D

theorem correction_apply (H : R) (x : R × R) :
    (correction D H).τ₂ x = (0,x.1 * H) := rfl

theorem correction_comp (H J : R) : correction D H ≫ correction D J = 0 := by
  apply ShortComplex.hom_ext
  · exact Limits.zero_comp
  · apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => Prod.ext rfl (zero_mul J)
  · exact Limits.zero_comp

def shear (H : R) : thick D ≅ thick D where
  hom := 𝟙 _ + correction D H
  inv := 𝟙 _ - correction D H
  hom_inv_id := by
    rw [Preadditive.comp_sub,Category.comp_id,Preadditive.add_comp,
      Category.id_comp,correction_comp,add_zero,add_sub_cancel_right]
  inv_hom_id := by
    rw [Preadditive.comp_add,Category.comp_id,Preadditive.sub_comp,
      Category.id_comp,correction_comp,sub_zero,sub_add_cancel]

theorem shear_apply (H : R) (x : R × R) :
    (shear D H).hom.τ₂ x = (x.1,x.2 + x.1 * H) := Prod.ext (add_zero _) rfl

theorem shear_inverse (H : R) (x : R × R) :
    (shear D H).inv.τ₂ x = (x.1,x.2 - x.1 * H) := Prod.ext (sub_zero _) rfl

theorem shear_eps0 (H x : R) :
    (shear D H).hom.τ₂ (eps0 R x) = eps0 R ((shear D H).hom.τ₃ x) := by
  rw [shear_apply]
  exact Prod.ext rfl (congrArg (x + ·) (zero_mul H))

theorem shear_eps1 (H : R) (x : R × R) :
    (shear D H).hom.τ₁ (eps1 R x) = eps1 R ((shear D H).hom.τ₂ x) := by
  rw [shear_apply]
  exact add_zero _

end
end GLCSpencer
