import GLCJetCatEquiv

/-! The endpoint comparison distributes scalar extension over the
tensor product. The two endpoints need not give the same algebra. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower.Ten
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 230000
open LocalChart Glue Law Unframe
attribute [local instance] Glue.pullModule

variable {R B W : Type} [CommRing R] [CommRing B] [CommRing W]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (p q r : R →+* B)

def dist (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Pull p (M ⊗[R] N) ≃ₗ[B] (Pull p M ⊗[B] Pull p N) :=
  letI := p.toAlgebra
  AlgebraTensorModule.distribBaseChange R B M N

def join (x : Pull p M) (y : Pull p N) : Pull p (M ⊗[R] N) :=
  (dist p M N).symm (x ⊗ₜ[B] y)

theorem join_gen (x : M) (y : N) :
    join p (gen p x) (gen p y) = gen p (x ⊗ₜ[R] y) :=
  (dist p M N).symm_apply_apply (gen p (x ⊗ₜ[R] y))

theorem join_left (b : B) (x : Pull p M) (y : Pull p N) :
    join p (b • x) y = b • join p x y := by
  rw [join,← smul_tmul',map_smul,join]

theorem join_right (b : B) (x : Pull p M) (y : Pull p N) :
    join p x (b • y) = b • join p x y := by
  rw [join,tmul_smul,map_smul,join]

def product (f : Pull p M ≃ₗ[B] Pull q M) (g : Pull p N ≃ₗ[B] Pull q N) :
    Pull p (M ⊗[R] N) ≃ₗ[B] Pull q (M ⊗[R] N) :=
  (dist p M N).trans ((TensorProduct.congr f g).trans (dist q M N).symm)

theorem product_join (f : Pull p M ≃ₗ[B] Pull q M) (g : Pull p N ≃ₗ[B] Pull q N)
    (x : Pull p M) (y : Pull p N) :
    product p q f g (join p x y) = join q (f x) (g y) := by
  rw [product,LinearEquiv.trans_apply,join,LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply,TensorProduct.congr_tmul,join]

theorem product_gen (f : Pull p M ≃ₗ[B] Pull q M) (g : Pull p N ≃ₗ[B] Pull q N)
    (x : M) (y : N) :
    product p q f g (gen p (x ⊗ₜ[R] y)) = join q (f (gen p x)) (g (gen p y)) := by
  rw [← join_gen,product_join]

theorem on_pairs {Z : Type} [AddCommGroup Z] [Module B Z]
    {f g : Pull p (M ⊗[R] N) →ₗ[B] Z}
    (h : ∀ x : M, ∀ y : N, f (gen p (x ⊗ₜ[R] y)) = g (gen p (x ⊗ₜ[R] y)))
    (z : Pull p (M ⊗[R] N)) : f z = g z := by
  induction z using generate p with
  | hz => rw [map_zero,map_zero]
  | ha _ _ a b => rw [map_add,map_add,a,b]
  | hs _ _ a => rw [map_smul,map_smul,a]
  | hg t =>
    induction t using TensorProduct.induction_on with
    | zero => simp [gen]
    | add _ _ a b => simp only [gen,tmul_add,map_add] at *;rw [a,b]
    | tmul x y => exact h x y

theorem product_refl :
    product p p (LinearEquiv.refl B (Pull p M)) (LinearEquiv.refl B (Pull p N)) =
      LinearEquiv.refl B (Pull p (M ⊗[R] N)) := by
  apply LinearEquiv.ext
  exact on_pairs p (f := (product p p (LinearEquiv.refl B (Pull p M))
    (LinearEquiv.refl B (Pull p N))).toLinearMap) (g := LinearMap.id)
    (fun x y => (product_gen p p _ _ x y).trans (join_gen p x y))

theorem product_trans (f : Pull p M ≃ₗ[B] Pull q M) (g : Pull p N ≃ₗ[B] Pull q N)
    (a : Pull q M ≃ₗ[B] Pull r M) (b : Pull q N ≃ₗ[B] Pull r N) :
    (product p q f g).trans (product q r a b) =
      product p r (f.trans a) (g.trans b) := by
  apply LinearEquiv.ext
  intro z
  simp only [product,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    TensorProduct.congr_trans]

end
end GLCJet.Tower.Ten
