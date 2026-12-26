import GLCRelativeStageColimit
import GLCRightExactCycles

/-! Relative comparison on the strict Dold–Kan mapping object. The
bounded finite hypothesis is on the terms of the source itself. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory
open Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical
variable {J : Type u} [SmallCategory J] {F : J ⥤ SSet.{u}} {z : Cocone F}
  {K L X Y Z : SSet.{u}} {i : J}


open RightExact FieldStages.Weights
open SpaceBridge (Cell)
open scoped FieldStages.Weights
variable {k : Type u} [Field k] [IsFiltered J] {D : J ⥤ Ch k} {q : Cocone D} {A : Ch k}

def mappingColimit (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X)
    (lk : Finite (Cell L)) (kk : Finite (Cell K)) (d : L ⟶ K)
    (g : L ⟶ (D ⋙ underlyingHom A).obj i) :
    IsColimit (cone d g ((underlyingHom A).mapCocone q)) :=
  extensionsColimit (strictSpace h a) lk kk d g

theorem mappingLift (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X)
    (lk : Finite (Cell L)) (kk : Finite (Cell K)) (d : L ⟶ K)
    (g : L ⟶ (D ⋙ underlyingHom A).obj i)
    (f : K ⟶ (underlyingHom A).obj q.pt)
    (e : d ≫ f = g ≫ (underlyingHom A).map (q.ι.app i)) :
    ∃ j : J, ∃ p : i ⟶ j, ∃ x : K ⟶ (underlyingHom A).obj (D.obj j),
      d ≫ x = g ≫ (underlyingHom A).map (D.map p) ∧
      x ≫ (underlyingHom A).map (q.ι.app j) = f := by
  obtain ⟨r,x,u,v⟩ := lift (strictSpace h a) lk kk d g f e
  exact ⟨r.right,r.hom,x,u,v⟩

/-- Potentially different paths out of the boundary stage become
literally equal. The two representatives then agree relative to that
same transported boundary, with no retracts of transition maps. -/
theorem mappingMeet (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X)
    (kk : Finite (Cell K)) (d : L ⟶ K) (g : L ⟶ (D ⋙ underlyingHom A).obj i)
    {j l : J} (p : i ⟶ j) (s : i ⟶ l)
    (x : K ⟶ (D ⋙ underlyingHom A).obj j) (y : K ⟶ (D ⋙ underlyingHom A).obj l)
    (ex : d ≫ x = g ≫ (D ⋙ underlyingHom A).map p)
    (ey : d ≫ y = g ≫ (D ⋙ underlyingHom A).map s) :
    x ≫ (underlyingHom A).map (q.ι.app j) = y ≫ (underlyingHom A).map (q.ι.app l) ↔
    ∃ m : J, ∃ (u : j ⟶ m) (v : l ⟶ m), p ≫ u = s ≫ v ∧
      x ≫ (D ⋙ underlyingHom A).map u = y ≫ (D ⋙ underlyingHom A).map v ∧
      d ≫ x ≫ (D ⋙ underlyingHom A).map u = g ≫ (D ⋙ underlyingHom A).map (p ≫ u) ∧
      d ≫ y ≫ (D ⋙ underlyingHom A).map v = g ≫ (D ⋙ underlyingHom A).map (p ≫ u) := by
  have b := together (strictSpace h a) kk (r:=Under.mk p) (s:=Under.mk s) x y
  constructor
  · intro e
    obtain ⟨m,u,v,w⟩ := b.mp e
    have c : p ≫ u.right = s ≫ v.right := (Under.w u).trans (Under.w v).symm
    refine ⟨m.right,u.right,v.right,c,w,?_,?_⟩
    · rw [← assoc,ex,assoc,Functor.map_comp]
    · rw [← assoc,ey,assoc,c,Functor.map_comp]
  rintro ⟨m,u,v,w,e,-,-⟩
  exact b.mpr ⟨Under.mk (p ≫ u),Under.homMk u rfl,Under.homMk v w.symm,e⟩

end GLCFoundations.FilteredField.RelativeStage
