import GLCEqualRectShape
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.EqualRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open PairRect (generator K detect)
local notation "N" => LinearPost.nerve k

theorem far (i : Fin 2) (x : S _⦋4⦌) :
    (mixed S 2).δ i x = S.δ i.castSucc.castSucc.castSucc x := by
  change S.map (both (SimplexCategory.δ i) (𝟙 ⦋2⦌)).op x = _
  rw [show both (SimplexCategory.δ i) (𝟙 ⦋2⦌) =
      SimplexCategory.δ i.castSucc.castSucc.castSucc from by
    ext j : 3; fin_cases i <;> fin_cases j <;> rfl]; rfl

theorem view (x : S _⦋4⦌) :
    (reindex S (SimplexCategory.δ (0 : Fin 3))).app (op ⦋1⦌) x = S.δ 2 x ∧
    (reindex S (SimplexCategory.δ (1 : Fin 3))).app (op ⦋1⦌) x = S.δ 3 x := by
  constructor
  · change S.map (both (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 3))).op x = _
    rw [show both (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 3)) =
      SimplexCategory.δ (2 : Fin 5) from by ext i : 3; fin_cases i <;> rfl]; rfl
  change S.map (both (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).op x = _
  rw [show both (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3)) =
    SimplexCategory.δ (3 : Fin 5) from by ext i : 3; fin_cases i <;> rfl]; rfl

namespace Steps
variable {d : Shape (LinearPost.nerve k)} (p : Steps (read d))

/-- The full first comparison has tail C'→C→D. Its two restrictions
are the original and intermediate diagrams, on all cells. -/
theorem target_comparison :
    ∃ F : K ⟶ mixed N 2, (∀ b, F.app _ (generator b) = p.target b) ∧
      F ≫ reindex N (SimplexCategory.δ (0 : Fin 3)) = d ∧
      read (F ≫ reindex N (SimplexCategory.δ (1 : Fin 3))) = p.middle := by
  obtain ⟨F,h⟩ := degenerate (S:=mixed N 2) p.target (by
    intro b a i
    rw [far,far]
    fin_cases i
    · exact (p.t0 b).trans ((congrArg DoubleRect.turn (shared d b a).1).trans (p.t0 a).symm)
    exact (p.t1 b).trans ((congrArg DoubleRect.turn (shared d b a).2).trans (p.t1 a).symm))
  refine ⟨F,h,detect fun b => ?_,funext fun b => ?_⟩
  · exact (congrArg ((reindex N (SimplexCategory.δ (0 : Fin 3))).app (op ⦋1⦌)) (h b)).trans
      ((view _).1.trans (p.t2 b))
  exact (congrArg ((reindex N (SimplexCategory.δ (1 : Fin 3))).app (op ⦋1⦌)) (h b)).trans
    ((view _).2.trans (p.t3 b))

end Steps

end GLCFoundations.EqualRect
