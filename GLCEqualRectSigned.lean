import GLCEqualRectSquare
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.EqualRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open LinearPost.Signed (track track_injective)
open FiberCone.Cospan (line z)
open PairRect.Sample (arrowAt A signs)
open FiberCone (push push_eq)
namespace Signed
abbrev B := M line Square.Rational.C
abbrev g : A ⟶ B := Control.h
abbrev h : B ⟶ bundle (𝟙 B) := PathRect.back (𝟙 B)

theorem comp (f : line ⟶ line) (r : line ⟶ Square.Rational.C) :
    push ℚ line f ≫ push ℚ line r = push ℚ line (f ≫ r) := by
  rw [push_eq,push_eq,push_eq,postcompose_comp,Functor.map_comp,Functor.map_comp]

theorem loop (a : ℚ) : (hom A B).δ 0 (track a) = homEquiv' _ _ g ∧
    (hom A B).δ 1 (track a) = homEquiv' _ _ g := by
  have e := Control.finish a
  unfold Control.f Control.g z at e
  rw [comp,zero_comp] at e
  have v := trianglePath_src (Control.raw a)
  rw [(Control.fixed a).2.2] at v
  exact ⟨e,v⟩

theorem ends (b : Bool) (a : ℚ) :
    (hom A B).δ 0 (track a) = homEquiv' _ _ (arrowAt b ≫ g) := by
  have e : arrowAt b ≫ g = g := by
    cases b
    · change push ℚ line z ≫ push ℚ line (0 : line ⟶ Square.Rational.C) = _
      rw [comp,comp_zero]
    exact id_comp _
  rw [e]
  exact (loop a).1

abbrev lifted (a : ℚ) := Three.post h (track a)

theorem distinguish : Function.Injective lifted := by
  intro a b e
  apply track_injective
  exact congrArg (Three.post (proj (𝟙 B))) e

theorem lifted_end (b : Bool) (a : ℚ) :
    (hom A _).δ 0 (lifted a) = homEquiv' _ _ (arrowAt b ≫ g ≫ h) := by
  rw [← assoc]
  exact Three.post_end h (track a) 0 _ (ends b a)

local notation "N" => LinearPost.nerve ℚ
def tile (b : Bool) (a : ℚ) : N _⦋3⦌ :=
  (postSquare (arrowAt b) g h (track a) (ends b a)).tetrahedron

theorem faces (b : Bool) (a : ℚ) :
    (N).δ 0 (tile b a) = triangle g h ∧
    (N).δ 1 (tile b a) = triangle g h ∧
    (N).δ 2 (tile b a) = withPath (arrowAt b) (g ≫ h) (lifted a) (lifted_end b a) ∧
    (N).δ 3 (tile b a) = withPath (arrowAt b) g (track a) (ends b a) :=
  post_faces (arrowAt b) g h (track a) (ends b a) g (loop a).2 _ (lifted_end b a) rfl

end Signed

end GLCFoundations.EqualRect
