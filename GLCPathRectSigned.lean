import GLCPathRectTetra
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PathRect
open scoped Classical LinearPost
open CoherentNerve LinearPost
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}

open scoped FieldStages.Weights
open Signed
open FiberCone.Cospan (line z)
open Square.Rational (side C)
namespace Control

abbrev raw (a : ℚ) := (toModules line).app _ (side a)
abbrev f := FiberCone.push ℚ line z
abbrev g := FiberCone.push ℚ line (CochainComplex.mappingCone.inr z)
abbrev h := FiberCone.push ℚ line (0 : line ⟶ C)

theorem arrow_heq {x y : (LinearPost.nerve ℚ) _⦋1⦌} (e : x = y) :
    HEq (arrow x) (arrow y) := by subst y; rfl

set_option maxHeartbeats 700000 in
theorem fixed (a : ℚ) : short01 (raw a) = f ∧ short12 (raw a) = g ∧ long02 (raw a) = h := by
  have b := Square.Rational.side_faces a
  have e (i : Fin 3) : (LinearPost.nerve ℚ).δ i (raw a) =
      (toModules line).app _ (Square.Rational.N.δ i (side a)) :=
    (congrFun ((toModules line).naturality (SimplexCategory.δ i).op) _).symm
  refine ⟨?_,?_,?_⟩
  · have l := e 2
    rw [b.1] at l
    have w := arrow_heq l
    have v := heq_of_eq (arrow_eq line z)
    exact eq_of_heq (w.trans v)
  · have l := e 0
    rw [b.2.1] at l
    have w := arrow_heq l
    have v := heq_of_eq (arrow_eq line (CochainComplex.mappingCone.inr z))
    exact eq_of_heq (w.trans v)
  · have l := e 1
    rw [b.2.2] at l
    have w := arrow_heq l
    have v := heq_of_eq (arrow_eq line (0 : line ⟶ C))
    exact eq_of_heq (w.trans v)

theorem finish (a : ℚ) : (hom _ _).δ 0 (track a) = homEquiv' _ _ (f ≫ g) := by
  have q := trianglePath_tgt (raw a)
  rw [(fixed a).1,(fixed a).2.1] at q
  exact q

def changed (a : ℚ) : M line line ⟶ bundle g := raisePath f g (track a) (finish a)

theorem unchanged (a : ℚ) :
    changed a ≫ proj g = f ∧ changed a ≫ start g = h ∧ pre (changed a) (walk g) = track a := by
  refine ⟨rfl,raise_start f g (track a) (finish a) h ?_,raise_walk f g (track a) (finish a)⟩
  have q := trianglePath_src (raw a)
  rw [(fixed a).2.2] at q
  exact q

theorem changed_injective : Function.Injective changed := by
  intro a b e
  apply track_injective
  rw [← (unchanged a).2.2,← (unchanged b).2.2,e]

end Control

end GLCFoundations.PathRect
