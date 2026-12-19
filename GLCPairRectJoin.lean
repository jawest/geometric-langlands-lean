import GLCPairRectCone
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

/- Any two triangles with matching legs determine the whole cocone.
No separate choices on degenerate simplices are needed. -/
variable (T : Bool → S _⦋2⦌)
def tileMap (b : Bool) : Δ[1] ⟶ mixed S 0 :=
  (SSet.yonedaEquiv (X := mixed S 0) (n := ⦋1⦌)).symm (T b)

def Matches : Prop := ∀ b a, S.δ 0 (T b) = S.δ 0 (T a) ∧ S.δ 1 (T b) = S.δ 1 (T a)
variable (e : Matches T)

include e in
theorem common_tile (b a : Bool) (i : Fin 2) (t : SimplexCategoryᵒᵖ) :
    (tileMap T b).app t (stdSimplex.const 1 i t) =
    (tileMap T a).app t (stdSimplex.const 1 i t) := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have q : (mixed S 0).δ j (T b) = (mixed S 0).δ j (T a) := by
    rw [face1,face1]
    fin_cases i
    · exact (e b a).2
    exact (e b a).1
  have f : SimplexCategory.const t.unop ⦋1⦌ i =
      SimplexCategory.const t.unop ⦋0⦌ 0 ≫ SimplexCategory.δ j := by
    ext x : 3; fin_cases i <;> rfl
  change (mixed S 0).map (SimplexCategory.const t.unop ⦋1⦌ i).op (T b) =
    (mixed S 0).map (SimplexCategory.const t.unop ⦋1⦌ i).op (T a)
  rw [f,op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply]
  exact congrArg ((mixed S 0).map _) q

def joinCells (e : Matches T) : K ⟶ mixed S 0 :=
  atTime _ 0 ≫ paste (fun b => forgetTime ≫ tileMap T b)
    (fun b a i t _ => common_tile T e b a i t)

theorem join_on (e : Matches T) (b : Bool) : (joinCells T e).app _ (generator b) = T b := by
  have h : tag (generator.{u} b) = b := by cases b <;> rfl
  change (tileMap T (tag (generator.{u} b))).app _ (word (generator.{u} b)) = _
  rw [h]
  have w : word (generator.{u} b) = ULift.up (𝟙 ⦋1⦌) := by
    apply stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i <;> rfl
  rw [w]
  exact (SSet.yonedaEquiv (X := mixed S 0) (n := ⦋1⦌)).apply_symm_apply (T b)

def joinCone (e : Matches T) : ConeData (joinCells T e ≫ diagram S 0) 0 where
  cells := joinCells T e
  tip := S.δ 0 (S.δ 1 (T false))
  base := rfl
  tail := by
    apply detect
    intro b
    change S.map (Cocones.back 1 0).op ((joinCells T e).app (op ⦋1⦌) (generator b)) =
      S.δ 0 (S.δ 1 (T false))
    rw [join_on,show Cocones.back 1 0 = SimplexCategory.δ (0 : Fin 2) ≫
      SimplexCategory.δ (1 : Fin 3) from by ext i : 3; fin_cases i; rfl,
      op_comp,FunctorToTypes.map_comp_apply]
    exact congrArg (S.δ 0) (e b false).2

end GLCFoundations.PairRect
