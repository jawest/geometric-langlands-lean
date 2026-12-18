import GLCSpencerThick

/-! Change of Spencer generator and inverse change on its elementary corrections. -/

namespace GLCSpencer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

open CategoryTheory
variable {R : Type u} [Ring R] {E D : R} {s t : R}

/-- The degree −1 generator for E corresponds to s times the one for D.
Both e₁ and εe₁ transform by right multiplication by s. -/
def rescale (h : E = s * D) : thick E ⟶ thick D where
  τ₁ := ModuleCat.ofHom (rightD s)
  τ₂ := ModuleCat.ofHom ((rightD s).prodMap (LinearMap.id : R →ₗ[R] R))
  τ₃ := 𝟙 _
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : R)
    change ((0 : R),-(x * s * D)) = (0 * s,-(x * E))
    rw [h,mul_assoc,zero_mul]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x.1 * s * D = x.1 * E
    rw [h,mul_assoc]

theorem rescale_comp (h : E = s * D) (h' : D = t * E) (e : s*t = 1) :
    rescale h ≫ rescale h' = 𝟙 (thick E) := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : R)
    change x * s * t = x
    rw [mul_assoc,e,mul_one]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : R × R)
    change (x.1 * s * t,x.2) = x
    rw [mul_assoc,e,mul_one]
  · exact Category.id_comp _

def rescaleIso (h : E = s * D) (h' : D = t * E) (e : s*t = 1) (e' : t*s = 1) :
    thick E ≅ thick D where
  hom := rescale h
  inv := rescale h'
  hom_inv_id := rescale_comp h h' e
  inv_hom_id := rescale_comp h' h e'

theorem rescale_eps0 (h : E = s * D) (x : R) :
    (rescale h).τ₂ (eps0 R x) = eps0 R ((rescale h).τ₃ x) :=
  Prod.ext (zero_mul s) rfl

theorem rescale_eps1 (h : E = s * D) (x : R × R) :
    (rescale h).τ₁ (eps1 R x) = eps1 R ((rescale h).τ₂ x) := rfl

theorem rescale_shear (h : E = s * D) (e : s*t = 1) (H : R) :
    (shear E H).hom ≫ rescale h = rescale h ≫ (shear D (t * H)).hom := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : R)
    change (x+0) * s = x * s + 0
    rw [add_zero,add_zero]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (((shear E H).hom.τ₂ x).1 * s, ((shear E H).hom.τ₂ x).2) =
      (shear D (t * H)).hom.τ₂ (x.1 * s,x.2)
    rw [shear_apply,shear_apply]
    dsimp only
    rw [← mul_assoc, mul_assoc x.1 s t,e,mul_one]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

end
end GLCSpencer
