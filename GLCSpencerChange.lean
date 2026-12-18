import GLCSpencerThick

/-! All strict ε-linear changes reducing to the identity are elementary. -/

namespace GLCSpencer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

open CategoryTheory
variable {R : Type u} [Ring R] (D : R)

def entry (f : thick D ⟶ thick D) : R := (f.τ₂ (1,0)).2

theorem entry_shear (H : R) : entry D (shear D H).hom = H := by
  rw [entry,shear_apply]
  exact (zero_add _).trans (one_mul H)

/-- A degree-zero map which commutes with ε and reduces to the identity
is determined by its one off-diagonal coefficient. -/
theorem strict_change (f : thick D ⟶ thick D)
    (h₀ : ∀ x : R, f.τ₃ x = x)
    (h₁ : ∀ x : R × R, (f.τ₂ x).1 = x.1)
    (e₀ : ∀ x : R, f.τ₂ (eps0 R x) = eps0 R (f.τ₃ x))
    (e₁ : ∀ x : R × R, f.τ₁ (eps1 R x) = eps1 R (f.τ₂ x)) :
    f = (shear D (entry D f)).hom := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : R)
    change f.τ₁ (eps1 R (x,0)) = x + (0 : R)
    rw [e₁,add_zero]
    exact h₁ (x,0)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : R × R)
    change f.τ₂ x = (shear D (entry D f)).hom.τ₂ x
    rw [shear_apply]
    have z : (f.τ₂.hom : R × R →ₗ[R] R × R) x =
        f.τ₂.hom (eps0 R x.2) + x.1 • f.τ₂.hom (1,0) := by
      rw [← map_smul,← map_add]
      apply congrArg f.τ₂.hom
      exact Prod.ext (show x.1 = 0 + x.1 * (1 : R) by simp)
        (show x.2 = x.2 + x.1 * (0 : R) by simp)
    refine Prod.ext (h₁ x) ?_
    have hx : f.τ₂.hom (eps0 R x.2) = eps0 R x.2 := (e₀ _).trans (congrArg _ (h₀ _))
    rw [hx] at z
    have a := congrArg (fun v : R × R => v.2) z
    exact a
  · apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (h₀ x).trans (add_zero x).symm

theorem entry_difference (H J : R) :
    entry D ((shear D H).hom ≫ (shear D J).inv) = H - J := by
  change ((shear D J).inv.τ₂ ((shear D H).hom.τ₂ (1,0))).2 = H - J
  rw [shear_apply,shear_inverse]
  simp

end
end GLCSpencer
