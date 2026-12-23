import GLCFaceEvaluationRoute
import GLCAmitsurCanonicalCosimplicial

open CategoryTheory
open scoped BigOperators
namespace GLCFaceCanonicalFits
open GLCSimplexFaces GLCFaceEvaluationRoute
open GLCAmitsurCohomologyRows GLCAmitsurCanonicalDiagram GLCAmitsurCanonicalCosimplicial
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (C : Complex A)

abbrev restricted : Faces ⥤ Complex A := inclusion ⋙ canonical (B := B) C

def canonicalFits : Fits (restricted (B := B) C) (bicomplex (diagram (B := B) C)) where
  identify p := Iso.refl _
  horizontal p := by
    change (bicomplex (diagram (B := B) C)).d p (p+1) ≫ 𝟙 _ =
      ∑ j : Fin (p+2), (-1 : ℤ)^j.val •
        (𝟙 _ ≫ (canonical (B := B) C).map (SimplexCategory.δ j))
    simp only [Category.comp_id, Category.id_comp]
    unfold bicomplex
    rw [CochainComplex.of_d, ← alternating_read (B := B) C p]
    rfl

end
end GLCFaceCanonicalFits
