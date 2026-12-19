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
open CoherentNerve

/-- A transition with its three old edges and its actual long path.
The supplied objects may be merely propositionally equal to the vertices. -/
theorem align (T : (LinearPost.nerve k) _⦋2⦌) (f : A ⟶ B) (g : A ⟶ C) (h : B ⟶ C)
    (a : edge (short01 T) = edge f) (b : edge (long02 T) = edge g)
    (c : edge (short12 T) = edge h)
    (t : underlying A ⊗ I ⟶ underlying C)
    (e : HEq (film (trianglePath T)) t) :
    ∃ j : A ⟶ bundle h, j ≫ proj h = f ∧ j ≫ PathRect.start h = g ∧
      underlyingMap j ▷ I ≫ film (walk h) = t ∧
      edge (stepMap g h j) = edge (TailChart.transition T) ∧
      edge (PathRect.start g) = (LinearPost.nerve k).δ 1
        (PairRect.corner ((LinearPost.nerve k).δ 1 T)) := by
  have x : T.obj (CoherentNerve.Corner.pt (CoherentNerve.Corner.first 2)) = A :=
    congrArg (fun v => v.obj (edgePoint 0)) a
  have y : T.obj (CoherentNerve.Corner.pt (CoherentNerve.Span.mid 0)) = B :=
    congrArg (fun v => v.obj (edgePoint 1)) a
  have z : T.obj (CoherentNerve.Corner.pt (CoherentNerve.Corner.last 2)) = C :=
    congrArg (fun v => v.obj (edgePoint 1)) c
  subst A B C
  have aa : short01 T = f := edge_injective a
  have bb : long02 T = g := edge_injective b
  have cc : short12 T = h := edge_injective c
  subst f g h
  exact ⟨PathRect.first T,(edges T).1,(edges T).2.1,
    (path_link _ _ _ (edges T).2.2).trans (eq_of_heq e),rfl,(TailChart.read_leg _).symm⟩

end GLCFoundations.Spaces.Ray
