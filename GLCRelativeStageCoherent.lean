import GLCRelativeStageRealize
import GLCRelativeStageMapping

/-! A fixed short edge may have arbitrary target. Only the source
of the moving track must be bounded with finite-dimensional terms.
For the right slice we allow arbitrary flags, not just the image of
the enriched Hom. The initial face there is constant by definition. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
universe u v
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
variable {J : Type u} [SmallCategory J] [IsFiltered J] {i : J}

open RightExact ConeTrack CoherentNerve
variable {k : Type u} [Field k] {A B : Ch k} {D : J ⥤ Ch k} {q : Cocone D}

/-- `Track.simplex`, `Track.faces` and `Track.recover` turn the witness
into the actual coherent 2-simplex and read its signed path back. -/
theorem liftTrack (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X)
    (f : A ⟶ B) (g : B ⟶ D.obj i) (l : A ⟶ D.obj i)
    (w : Track f (g ≫ q.ι.app i) (l ≫ q.ι.app i)) :
    ∃ j : J, ∃ p : i ⟶ j, ∃ y : Track f (g ≫ D.map p) (l ≫ D.map p),
      ((FiberCone.push k A (q.ι.app j)).app (op ⦋1⦌)).hom y.path = w.path ∧
      (w.read ≠ 0 → y.read ≠ 0) :=
  liftTrackOf (strictSpace h a) f g l w

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k

/-- For n=1 this lifts a tetrahedron, retaining three arbitrary given
triangular sides and the constant initial face. The cocone equality is
on the entire right simplex including every interior flag. -/
theorem liftRightFaces (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X)
    {n : ℕ} (b : Fin (n+2) → (rightMaps k (D.obj i) A) _⦋n⦌)
    (x : (rightMaps k q.pt A) _⦋n+1⦌)
    (e : ∀ r, (rightMaps k q.pt A).δ r x =
      (FiberCone.rightPush k A (q.ι.app i)).app _ (b r)) :
    ∃ j : J, ∃ p : i ⟶ j, ∃ y : (rightMaps k (D.obj j) A) _⦋n+1⦌,
      (FiberCone.rightPush k A (q.ι.app j)).app _ y = x ∧
      (∀ r : Fin (n+2), (mappingNerve k).δ r.castSucc y.val =
        ((FiberCone.rightPush k A (D.map p)).app _ (b r)).val) ∧
      (mappingNerve k).δ (Fin.last (n+2)) y.val =
        (mappingNerve k).map (SimplexCategory.const ⦋n+1⦌ ⦋0⦌ 0).op (Right.point A) := by
  obtain ⟨j,p,y,t,c⟩ := liftFaces (strictRight h a) (i:=i) (n:=n) b x e
  exact ⟨j,p,y,t,nerveBoundary (A:=A) (T:=D.obj j) y
    (fun r => (FiberCone.rightPush k A (D.map p)).app _ (b r)) c⟩

end GLCFoundations.FilteredField.RelativeStage
