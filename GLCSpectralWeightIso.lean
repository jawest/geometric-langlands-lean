import GLCSpectralWeightCoaction

/-! # Graded bijections yield strict equivariant isomorphisms -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}
open scoped TensorProduct DirectSum
open LaurentPolynomial
variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable {A B : Coacted k} (f : A ⟶ B)

def strictIso (h : Function.Bijective f.val.val)
    (hgr : ∀ j x, f.val.val x ∈ B.base.M.gr j → x ∈ A.base.M.gr j) : A ≅ B := by
  let g := (LinearEquiv.ofBijective f.val.val h).symm.toLinearMap
  have fg (x) : f.val.val (g x) = x := (LinearEquiv.ofBijective f.val.val h).apply_symm_apply x
  have gf (x) : g (f.val.val x) = x := (LinearEquiv.ofBijective f.val.val h).symm_apply_apply x
  let u : B.base ⟶ A.base :=
    ⟨g, fun j y hy => hgr j _ (by rw [fg]; exact hy), by
      intro x
      apply h.1
      rw [fg,f.val.property.2.1,fg],by
      intro x
      apply h.1
      rw [fg,f.val.property.2.2,fg]⟩
  have hu : Equivariant (A := B) (B := A) u := by
    apply (equivariant_iff _).mpr
    intro i x
    apply h.1
    change f.val.val ((project A i).val (g x)) = f.val.val (g _)
    rw [← (equivariant_iff _).mp f.property,fg,fg]
  exact ⟨f,⟨u,hu⟩,Subtype.ext (Subtype.ext (LinearMap.ext gf)),
    Subtype.ext (Subtype.ext (LinearMap.ext fg))⟩

end
end GLCSpectral.Weight
