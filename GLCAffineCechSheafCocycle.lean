import GLCAffineCechMiddleEndpoint
import GLCAffineCechRightAlignment

/-! The associated-sheaf Čech cocycle on the actual affine triple overlap. -/

open CategoryTheory GLCAffineCechAlignmentTools

namespace GLCAffineTripleSheaf
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 120000
set_option maxRecDepth 220

-- Each normalized face supplies its own pair of coordinates. Identify them
-- in an abstract category so no rewriting unfolds the concrete pullbacks.
private theorem glue_faces {C : Type u} [Category.{v} C] {X₁ X₂ X₃ M₁ M₂ M₃ : C}
    {x x' : X₁ ≅ M₁} {y y' : X₂ ≅ M₂} {z z' : X₃ ≅ M₃}
    {i₁₂ : X₁ ≅ X₂} {i₂₃ : X₂ ≅ X₃} {i₁₃ : X₁ ≅ X₃}
    {m₁₂ : M₁ ⟶ M₂} {m₂₃ : M₂ ⟶ M₃} {m₁₃ : M₁ ⟶ M₃}
    (hx : x = x') (hy : y = y') (hz : z = z')
    (h₁₂ : i₁₂.hom ≫ y.hom = x.hom ≫ m₁₂)
    (h₂₃ : i₂₃.hom ≫ z'.hom = y'.hom ≫ m₂₃)
    (h₁₃ : i₁₃.hom ≫ z.hom = x'.hom ≫ m₁₃)
    (h : m₁₂ ≫ m₂₃ = m₁₃) :
    i₁₂ ≪≫ i₂₃ = i₁₃ := by
  subst x' y' z'
  exact (cocycle_iff_model x y z i₁₂ i₂₃ i₁₃ m₁₂ m₂₃ m₁₃ h₁₂ h₂₃ h₁₃).mpr h

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)

/-- The actual pullback transitions of the associated sheaf of a coaction
datum satisfy the Čech cocycle on the affine triple overlap. -/
theorem cocycle :
    transition₁₂ A B P D ≪≫ transition₂₃ A B P D = transition₁₃ A B P D :=
  glue_faces (GLCAffineCechFirstEndpoint.shared_first A B P)
    (GLCAffineCechMiddleEndpoint.shared_middle A B P)
    (GLCAffineCechRightAlignment.shared_third A B P)
    (GLCAffineCechSheafLift12.transition_normalized A B P D)
    (GLCAffineCechSheafLift23.transition_normalized A B P D)
    (GLCAffineCechSheafLift13.transition_normalized A B P D)
    (GLCAffineCechLift.normalized_triangle A B P D)

end GLCAffineTripleSheaf
