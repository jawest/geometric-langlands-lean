import GLCRelativeStageLift

/-! All finite-parameter lifts and eventual identifications assemble
degreewise into one colimit in simplicial sets. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory
open Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical
variable {J : Type u} [SmallCategory J] {F : J ⥤ SSet.{u}} {z : Cocone F}
  {K L X Y Z : SSet.{u}} {i : J}

open SpaceBridge (Cell)
variable [IsFiltered J]

def extensionsColimit (h : IsColimit z) (lk : Finite (Cell L)) (kk : Finite (Cell K))
    (d : L ⟶ K) (g : L ⟶ F.obj i) : IsColimit (cone d g z) := by
  apply evaluationJointlyReflectsColimits
  intro t
  let B := stages d g ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj t
  apply Nonempty.some
  apply (Types.isColimit_iff_bijective_desc _).mpr
  constructor
  · intro x y
    obtain ⟨r,v,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨s,w,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    obtain ⟨l,p,q,a⟩ := (meet_cell h kk d g t (r:=r) (s:=s) v w).mp e
    exact (Types.Quot.map_ι (F:=B) (f:=p) v).symm.trans
      ((congrArg (Types.Quot.ι B l) a).trans (Types.Quot.map_ι (F:=B) (f:=q) w))
  intro x
  obtain ⟨r,y,e⟩ := lift_cell h lk kk d g t x
  exact ⟨Types.Quot.ι B r y,e⟩

def iso (h : IsColimit z) (lk : Finite (Cell L)) (kk : Finite (Cell K))
    (d : L ⟶ K) (g : L ⟶ F.obj i) :
    colimit (stages d g) ≅ extensions d (g ≫ z.ι.app i) :=
  (colimit.isColimit (stages d g)).coconePointUniqueUpToIso (extensionsColimit h lk kk d g)

theorem iso_leg (h : IsColimit z) (lk : Finite (Cell L)) (kk : Finite (Cell K))
    (d : L ⟶ K) (g : L ⟶ F.obj i) (r : Under i) :
    colimit.ι (stages d g) r ≫ (iso h lk kk d g).hom =
      forward d (z.ι.app r.right) (leg g z r) :=
  (colimit.isColimit (stages d g)).fac (cone d g z) r

end GLCFoundations.FilteredField.RelativeStage
