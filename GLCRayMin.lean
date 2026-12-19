import GLCRayMotion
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

def earlier (i j : I.{0}.obj t) : I.{0}.obj t :=
  ULift.up (SimplexCategory.Hom.mk ⟨fun l => min (i.down.toOrderHom l) (j.down.toOrderHom l),
    fun _ _ h => min_le_min (i.down.toOrderHom.monotone h) (j.down.toOrderHom.monotone h)⟩)

theorem low (i : I.{0}.obj t) :
    earlier (clock t 0) i = clock t 0 ∧ earlier i (clock t 0) = clock t 0 := by
  constructor <;> refine ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_)))
  · exact min_eq_left (Fin.zero_le _)
  exact min_eq_right (Fin.zero_le _)

theorem high (i : I.{0}.obj t) :
    earlier (clock t 1) i = i ∧ earlier i (clock t 1) = i := by
  constructor <;> refine ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_)))
  · exact min_eq_right (Fin.le_last _)
  exact min_eq_left (Fin.le_last _)

variable (g : A ⟶ C) (h : B ⟶ C) (j : A ⟶ bundle h)

abbrev stepMap := (proj g ≫ j) + TailChart.offset g h

/-- At simplex x and times s,t use the given track at min(s,t) plus
the difference of the source path at s from its final value. -/
def tile : (underlying (bundle g) ⊗ I) ⊗ I ⟶ underlying C where
  app t x :=
    (film (walk h)).app t ((j.app t).hom (base x.1.1), earlier x.1.2 x.2) +
    (film (walk h)).app t (((TailChart.offset g h).app t).hom x.1.1,x.1.2)
  naturality := by
    intro t s f
    funext x
    refine Eq.trans ?_ (map_add (C.map f).hom _ _).symm
    refine congrArg₂ (fun a b : C.obj s => a + b) ?_ ?_
    · exact (congrArg (fun v => (film (walk h)).app s (v,earlier (I.map f x.1.2) (I.map f x.2)))
        (component j f (base x.1.1)).symm).trans
        (congrFun ((film (walk h)).naturality f) ((j.app t).hom (base x.1.1),earlier x.1.2 x.2))
    exact (congrArg (fun v => (film (walk h)).app s (v,I.map f x.1.2))
      (component (TailChart.offset g h) f x.1.1).symm).trans
      (congrFun ((film (walk h)).naturality f) (((TailChart.offset g h).app t).hom x.1.1,x.1.2))

end GLCFoundations.Spaces.Ray
