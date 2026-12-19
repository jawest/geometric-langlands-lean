import GLCRayAlign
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

open scoped FieldStages.Weights LinearPost
open LinearPost CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights (Ch ambient)
open FieldStages.Weights.Telescope
open SimplicialModule (underlying underlyingMap)
variable {F : Type} [Field F] (A : Ch F) (d : naturals ⟶ ambient F)

abbrev node (i : ℕ) := M A (Coherent.obj d i)
abbrev goal := M A (Coherent.apex d)
abbrev legAt (i : ℕ) : node A d i ⟶ goal A d := FiberCone.push F A (Coherent.leg d i)
abbrev advance (i : ℕ) : node A d i ⟶ node A d (i+1) :=
  FiberCone.push F A (Coherent.stepMap d i)
abbrev old (i : ℕ) := (toModules A).app (op ⦋2⦌) (Coherent.cell d (Nat.le_succ i))

theorem push_film {B C B' C' : Ch F} (x : B = B') (y : C = C')
    (v : (sHom B C) _⦋1⦌) :
    HEq (film ((act A B C).app (op ⦋1⦌) v))
      (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
        ((Spaces.action A B' C').app (op ⦋1⦌) (Right.move x y v)))) := by
  subst B' C'
  rw [← act_realize]
  exact heq_of_eq (read_film _).symm

theorem read_old (i : ℕ) :
    HEq (film (trianglePath (old A d i))) ((imageTracks A d).atStep i) := by
  let h := Nat.le_succ i
  have e := push_film A (Coherent.src d h) (Coherent.dst d h)
    (trianglePath (Coherent.cell d h))
  change HEq _ (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (Spaces.path A d h)))
  rw [Spaces.path_post]
  exact e

theorem data_exists (i : ℕ) :
    ∃ j : node A d i ⟶ PathRect.bundle (legAt A d (i+1)),
      j ≫ PathRect.proj _ = advance A d i ∧ j ≫ PathRect.start _ = legAt A d i ∧
      underlyingMap j ▷ I ≫ film (PathRect.walk _) = (imageTracks A d).atStep i ∧
      edge (stepMap (legAt A d i) (legAt A d (i+1)) j) =
        edge (TailChart.transition (old A d i)) ∧
      edge (PathRect.start (legAt A d i)) = (LinearPost.nerve F).δ 1
        (PairRect.corner ((LinearPost.nerve F).δ 1 (old A d i))) := by
  have r (l : Fin 3) : (LinearPost.nerve F).δ l (old A d i) =
      (toModules A).app _ ((ambient F).δ l (Coherent.cell d (Nat.le_succ i))) :=
    (congrFun ((toModules A).naturality (SimplexCategory.δ l).op) _).symm
  obtain ⟨u,v,w⟩ := Coherent.faces d (Nat.le_succ i)
  refine align _ _ _ _ ?_ ?_ ?_ _ (read_old A d i)
  · unfold short01; rw [edge_arrow,r,u,LinearPost.edge_eq];rfl
  · unfold long02; rw [edge_arrow,r,v,LinearPost.edge_eq]
  unfold short12; rw [edge_arrow,r,w,LinearPost.edge_eq]

end GLCFoundations.Spaces.Ray
