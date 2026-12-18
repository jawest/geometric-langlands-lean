import GLCSpectralGammaCone

/-! # Strict naturality of the signed fiber sequence -/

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

variable {U D : Type u} [AddCommGroup U] [Module k U] [AddCommGroup D] [Module k D]
  {A : Data k V} {B : Data k W} {A' : Data k U} {B' : Data k D}
  (f : Morph A B) (g : Morph A' B') (a : Morph A A') (b : Morph B B')
  (e : ∀ x, b.f (f.f x) = g.f (a.f x))

def downMap : Morph (desuspend B) (desuspend B') where
  f := b.f
  degree j := b.degree (j-1)
  chain x := (map_neg b.f _).trans (congrArg Neg.neg (b.chain x))
  linear := b.linear

def mapFiber : Morph (fiber f) (fiber g) where
  f := b.f.prodMap a.f
  degree := by
    rintro j ⟨y,x⟩ h
    rw [fiber_grade] at h
    exact (fiber_grade _ _ _).mpr ⟨b.degree _ _ h.1,a.degree _ _ h.2⟩
  chain := by
    rintro ⟨y,x⟩
    rw [fiber_d]
    change (b.f (-(B.δ y + f.f x)), a.f (A.δ x)) = (fiber g).δ (b.f y,a.f x)
    rw [fiber_d,map_neg,map_add,e,b.chain,a.chain]
  linear x := Prod.ext (b.linear x.1) (a.linear x.2)

theorem enter_natural :
    thenMap (enterFiber f) (mapFiber f g a b e) = thenMap (downMap b) (enterFiber g) :=
  morph_ext (fun _ => Prod.ext rfl (map_zero a.f))

theorem forget_natural :
    thenMap (mapFiber f g a b e) (forgetFiber g) = thenMap (forgetFiber f) a :=
  morph_ext (fun _ => rfl)

include e in
theorem down_natural :
    thenMap (downMap f) (downMap b) = thenMap (downMap a) (downMap g) := by
  exact morph_ext e

end
end GLCSpectral.Koszul.Telescope
