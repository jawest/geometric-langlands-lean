import GLCFaceVertex
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! The actual integer-graded tensor source for a simplex-evaluation map. -/
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits HomologicalComplex
namespace GLCFaceEvaluationTensor
open GLCSimplexFaces GLCFaceResolution
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A : Type u} [CommRing A]

scoped instance curriedAdditive : (curriedTensor (ModuleCat.{u} A)).Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    funext Z
    change (f+g) ▷ Z = f ▷ Z + g ▷ Z
    simp

abbrev upGE := ComplexShape.embeddingUpIntGE 0
abbrev upLE := ComplexShape.embeddingUpIntLE 0
abbrev ZC := CochainComplex (ModuleCat.{u} A) ℤ

def base (T : CochainComplex (ModuleCat.{u} A) ℕ) : ZC (A := A) := T.extend upGE

def simplices (i : Faces) : ZC (A := A) := ((chains A).obj i).extend upLE

def simplexFamily : Faces ⥤ ZC (A := A) :=
  chains A ⋙ upLE.extendFunctor (ModuleCat.{u} A)

def middleFamily (T : CochainComplex (ModuleCat.{u} A) ℕ) : Faces ⥤ ZC (A := A) :=
  simplexFamily ⋙ ((curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj (base T) ⋙
      HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)

def middle (T : CochainComplex (ModuleCat.{u} A) ℕ) (i : Faces) : ZC (A := A) :=
  (middleFamily T).obj i

def middleMap (T : CochainComplex (ModuleCat.{u} A) ℕ) {i j : Faces} (f : i ⟶ j) :
    middle T i ⟶ middle T j := (middleFamily T).map f

end
end GLCFaceEvaluationTensor
