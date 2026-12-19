import GLCRaySides
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Ray
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
open Straight
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {D E : ℕ ⥤ SSet.{u}}

open scoped LinearPost
open SimplicialModule (underlying underlyingMap)
open LinearPost PathRect
variable {k : Type} [Field k] {A B C : Obj k}
local instance (k : Type) [Field k] : Preadditive (Obj k) := functorCategoryPreadditive

theorem film_injective {a b : (hom A B) _⦋1⦌} (e : film a = film b) : a = b := by
  rw [← read_film,← read_film] at e
  exact realize_injective A B _ (SSet.yonedaEquiv.symm.injective
    (MonoidalClosed.uncurry_injective e))

theorem constant_section (g : A ⟶ C) (h : B ⟶ C) (j : A ⟶ bundle h)
    (a : j ≫ PathRect.start h = g) :
    underlyingMap (PathRect.back g) ▷ I ≫ turn _ 1 ≫ tile g h j =
      film (PathRect.pre j (walk h)) := by
  rw [(sides g h j a).2.1,← Category.assoc,← MonoidalCategory.comp_whiskerRight]
  have e : underlyingMap (PathRect.back g) ≫ underlyingMap (proj g ≫ j) =
      underlyingMap j := congrArg (fun v => underlyingMap v)
        (show PathRect.back g ≫ proj g ≫ j = j by rw [← Category.assoc,back_proj,id_comp])
  rw [e]
  exact path_link h j _ rfl

namespace Signed
open FiberCone.Cospan (line)
open Square.Rational (C)
open PathRect.Control (h g changed unchanged)
open LinearPost.Signed (track track_injective)

def display (a : ℚ) : underlying (M line line) ⊗ I ⟶ underlying (M line Square.Rational.C) :=
  underlyingMap (PathRect.back h) ▷ I ≫ turn _ 1 ≫ tile h g (changed a)

theorem recover (a : ℚ) : display a = film (track a) := by
  exact (constant_section h g (changed a) (unchanged a).2.1).trans
    (congrArg film (unchanged a).2.2)

theorem distinct : display 1 ≠ display (-1) := by
  rw [recover,recover]
  exact fun e => (show (1 : ℚ) ≠ -1 by decide) (track_injective (film_injective e))

theorem nondegenerate (a : ℚ) (h : a ≠ 0) :
    ¬ ∃ x, display a = film ((hom (M line line) (M line Square.Rational.C)).σ 0 x) := by
  rintro ⟨x,e⟩
  rw [recover] at e
  exact LinearPost.Signed.moving h ⟨x,film_injective e.symm⟩
end Signed

end GLCFoundations.Spaces.Ray
