import GLCPairRectSigned
import GLCPairRectJoin
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PairRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open scoped FieldStages.Weights
open FiberCone.Cospan (line z)
open Square.Rational (C N path path_start path_end)
open LinearPost.Signed (track)
namespace Sample

abbrev f (b : Bool) : line ⟶ line := if b then 𝟙 line else z

theorem ends (b : Bool) (a : ℚ) :
    (sHom line C).δ 0 (path a) = homEquiv' _ _ (f b ≫ (0 : line ⟶ C)) := by
  rw [path_end,comp_zero]
  unfold z
  rw [zero_comp]

def input (b : Bool) (a : ℚ) : N _⦋2⦌ :=
  withPath (f b) (0 : line ⟶ C) (path a) (ends b a)

theorem input_faces (b : Bool) (a : ℚ) :
    N.δ 2 (input b a) = edge (f b) ∧ N.δ 0 (input b a) = edge (0 : line ⟶ C) ∧
    N.δ 1 (input b a) = edge (0 : line ⟶ C) :=
  withPath_faces _ _ _ (ends b a) _ (path_start a)

def raw (b : Bool) (a : ℚ) : (LinearPost.nerve ℚ) _⦋2⦌ :=
  (toModules line).app _ (input b a)

theorem raw_track (b : Bool) (a : ℚ) : trianglePath (raw b a) = track a := by
  have t : trianglePath (input b a) = path a := trianglePath_withPath _ _ _ _
  exact congrArg ((act line line C).app (op ⦋1⦌)) (t.trans (Square.Rational.actual_eq a).symm)

theorem raw_first (b : Bool) (a : ℚ) :
    (LinearPost.nerve ℚ).δ 2 (raw b a) = edge (arrowAt b) := by
  refine (congrFun ((toModules line).naturality (SimplexCategory.δ (2 : Fin 3)).op)
    (input b a)).symm.trans ?_
  change (toModules line).app _ (N.δ 2 (input b a)) = _
  rw [(input_faces b a).1,edge_eq]
  cases b
  · rfl
  apply congrArg edge
  change FiberCone.push ℚ line (𝟙 line) = 𝟙 _
  rw [FiberCone.push_eq,postcompose_id,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl

variable (a : Bool → ℚ)
theorem compatible_inputs : Matches (fun b => input b (a b)) := by
  intro i j
  exact ⟨(input_faces _ _).2.1.trans (input_faces _ _).2.1.symm,
    (input_faces _ _).2.2.trans (input_faces _ _).2.2.symm⟩

abbrev original := joinCone _ (compatible_inputs a)
abbrev mapped := (LinearPost.lift line _).app (op ⦋0⦌) (original a)

theorem cell_eq (b : Bool) : cell (mapped a) b = raw b (a b) :=
  congrArg ((toModules line).app (op ⦋2⦌)) (join_on _ (compatible_inputs a) b)

end Sample

end GLCFoundations.PairRect
