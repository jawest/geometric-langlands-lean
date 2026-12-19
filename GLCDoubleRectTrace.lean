import GLCDoubleRectCone
import GLCDoubleRectSample
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.DoubleRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

local notation "N" => LinearPost.nerve k

/-- The first strict arrow can be read without inspecting the chosen
horn fillers. It stores the prescribed 013 track. -/
theorem initial_arrow {T : N _⦋3⦌} (p : Panels T) :
    (N).δ 2 ((N).δ 2 (strict p.strictDiagram)) = edge (first ((N).δ 2 T)) := by
  have s (x : N _⦋4⦌) : (N).δ 2 ((N).δ 3 x) = (N).δ 2 ((N).δ 2 x) :=
    (N).δ_comp_δ_apply (i:=2) (j:=2) (by decide) x
  rw [← p.bottom,s,p.seam,← s,p.one]
  exact (congrArg ((N).δ 2) (bridge_faces ((N).δ 2 T)).2.2.1).trans
    (triangle_faces _ _).1

theorem named_arrow (T : N _⦋2⦌)
    (f : T.obj (ULift.up 0) ⟶ T.obj (ULift.up 1))
    (g : T.obj (ULift.up 1) ⟶ T.obj (ULift.up 2))
    (a : short01 T = f) (b : short12 T = g)
    (e : (hom _ _).δ 0 (trianglePath T) = homEquiv' _ _ (f ≫ g)) :
    edge (first T) = edge (raisePath f g (trianglePath T) e) := by
  subst f g
  rfl

open scoped FieldStages.Weights
open CoherentNerve.Cocones
open FiberCone.Cospan (line)
open PathRect.Control
namespace Sample

abbrev originalBase : Δ[2] ⟶ Square.Rational.N := SSet.yonedaEquiv.symm (triangle FiberCone.Cospan.z minus)

def cocone (a : ℚ) : ConeData originalBase 0 :=
  pack originalBase (input a) (by
    unfold originalBase
    rw [Equiv.apply_symm_apply,show front 2 0 = SimplexCategory.δ (3 : Fin 4)
      from by ext i : 3; fin_cases i <;> rfl]
    exact (faces a).2.2)

abbrev liftedCell (a : ℚ) : (LinearPost.nerve ℚ) _⦋3⦌ :=
  Cocones.read (DoubleRect.mapped line (cocone a))

theorem face (a : ℚ) : (LinearPost.nerve ℚ).δ 2 (liftedCell a) = raw a := by
  have u : liftedCell a = (toModules line).app _ (input a) :=
    (read_mapped line (cocone a)).trans (congrArg ((toModules line).app (op ⦋3⦌))
      (read_pack (n:=0) originalBase (input a) _))
  rw [u]
  exact (congrFun ((toModules line).naturality (SimplexCategory.δ (2 : Fin 4)).op) _).symm.trans
    (congrArg ((toModules line).app _) (faces a).2.1)

theorem sign (a : ℚ) (p : Panels (liftedCell a)) :
    (LinearPost.nerve ℚ).δ 2 ((LinearPost.nerve ℚ).δ 2 (strict p.strictDiagram)) =
      edge (changed a) := by
  rw [initial_arrow,face]
  exact named_arrow (raw a) f g (Control.fixed a).1 (Control.fixed a).2.1 (finish a)

end Sample

end GLCFoundations.DoubleRect
