import GLCSpectralGammaNatural

/-! # Identities and composition for localization and the closed fiber -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

variable [Module k[X] V] [IsScalarTower k k[X] V]
  (C : Data k V) (h : ∀ (p : k[X]) x, action C p x = p • x)
variable [Module k[X] W] [IsScalarTower k k[X] W]
  (B : Data k W) (b : ∀ (p : k[X]) x, action B p x = p • x) (f : Morph C B)

theorem local_id : localMap C h C h (ident C) = ident (localized C h) := by
  apply morph_ext
  intro x
  change baseMap C h C h (ident C) x = x
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul a v => exact base_tmul _ _ _ _ _ _ _

theorem gamma_id : gammaMap C h C h (ident C) = ident (gamma C h) := by
  apply morph_ext
  intro x
  change ((localMap C h C h (ident C)).f x.1,x.2) = x
  rw [local_id]; rfl

variable {U : Type u} [AddCommGroup U] [Module k U] [Module k[X] U] [IsScalarTower k k[X] U]
  (A : Data k U) (a : ∀ (p : k[X]) x, action A p x = p • x) (g : Morph B A)

theorem local_comp :
    localMap C h A a (thenMap f g) = thenMap (localMap C h B b f) (localMap B b A a g) := by
  apply morph_ext
  intro x
  change baseMap C h A a (thenMap f g) x = baseMap B b A a g (baseMap C h B b f x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add,map_add]
  | tmul p v => rw [base_tmul,base_tmul,base_tmul]; rfl

theorem gamma_comp :
    gammaMap C h A a (thenMap f g) = thenMap (gammaMap C h B b f) (gammaMap B b A a g) := by
  apply morph_ext
  intro x
  exact Prod.ext (congrArg (fun r : Morph (localized C h) (localized A a) => r.f x.1)
    (local_comp C h B b f A a g)) rfl

end
end GLCSpectral.Koszul.Telescope
