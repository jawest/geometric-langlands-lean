import GLCAffineTransportedTransition
open CategoryTheory ModuleCat
/-! Change of endpoint models and reduction of the Čech cocycle to model maps. -/

namespace GLCAffineCechAlignmentTools
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
/-- Changing the model isomorphism at either endpoint conjugates the model map
by exactly the two change-of-model isomorphisms. -/
theorem change_models {C : Type u} [Category.{v} C] {X Y M N M' N' : C}
    (x : X ≅ M) (y : Y ≅ N) (s : M ≅ M') (t : N ≅ N')
    (f : X ⟶ Y) (g : M ⟶ N) (h : f ≫ y.hom = x.hom ≫ g) :
    f ≫ (y ≪≫ t).hom = (x ≪≫ s).hom ≫ (s.inv ≫ g ≫ t.hom) := by
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc f y.hom, h, Category.assoc]

section Cocycle
variable {C : Type u} [Category.{v} C]
variable {X₁ X₂ X₃ M₁ M₂ M₃ : C}

/-- With one shared model at each endpoint, the sheaf cocycle is equivalent
to the equality of the two composed model maps. -/
theorem cocycle_iff_model
    (x₁ : X₁ ≅ M₁) (x₂ : X₂ ≅ M₂) (x₃ : X₃ ≅ M₃)
    (i₁₂ : X₁ ≅ X₂) (i₂₃ : X₂ ≅ X₃) (i₁₃ : X₁ ≅ X₃)
    (m₁₂ : M₁ ⟶ M₂) (m₂₃ : M₂ ⟶ M₃) (m₁₃ : M₁ ⟶ M₃)
    (h₁₂ : i₁₂.hom ≫ x₂.hom = x₁.hom ≫ m₁₂)
    (h₂₃ : i₂₃.hom ≫ x₃.hom = x₂.hom ≫ m₂₃)
    (h₁₃ : i₁₃.hom ≫ x₃.hom = x₁.hom ≫ m₁₃) :
    i₁₂ ≪≫ i₂₃ = i₁₃ ↔ m₁₂ ≫ m₂₃ = m₁₃ := by
  have h : (i₁₂ ≪≫ i₂₃).hom ≫ x₃.hom = x₁.hom ≫ (m₁₂ ≫ m₂₃) := by
    simp only [Iso.trans_hom, Category.assoc, h₂₃]
    rw [← Category.assoc i₁₂.hom x₂.hom, h₁₂, Category.assoc]
  constructor
  · intro e
    rw [e, h₁₃] at h
    exact (cancel_epi x₁.hom).mp h.symm
  · intro e
    apply Iso.ext
    apply (cancel_mono x₃.hom).mp
    rw [h, h₁₃, e]

end Cocycle
end
end GLCAffineCechAlignmentTools
