import GLCPairRectPrism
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

local notation "N" => LinearPost.nerve k
abbrev corner (x : N _⦋1⦌) := withPath (proj (arrow x)) (arrow x)
  (walk (arrow x)) (walk_end (arrow x))

def panel (T : N _⦋2⦌) : Δ[1] ⊗ Δ[1] ⟶ mixed N 0 :=
  wedge ≫ (yonedaEquiv (X := mixed N 0) (n := ⦋2⦌)).symm (bridge (short12 T) (first T))

theorem borders (T : N _⦋2⦌) :
    yonedaEquiv (atTime _ 0 ≫ panel T) = replacement T ∧
    yonedaEquiv (atTime _ 1 ≫ panel T) = T ∧
    yonedaEquiv (side 1 ≫ panel T) = corner ((N).δ 0 T) ∧
    yonedaEquiv (side 0 ≫ panel T) = (mixed N 0).σ (0 : Fin 1) ((N).δ 1 T) := by
  unfold panel
  obtain ⟨a,b,c,d⟩ := wedge_faces.{u+1}
  let z := bridge (short12 T) (first T)
  refine ⟨?_,?_,?_,?_⟩
  · rw [← assoc,a,pull_simplex,Equiv.apply_symm_apply]
    exact (face2 2 z).trans (bridge_faces T).2.2.1
  · rw [← assoc,b,pull_simplex,Equiv.apply_symm_apply]
    exact (face2 1 z).trans (bridge_faces T).2.1
  · rw [← assoc,c,pull_simplex,Equiv.apply_symm_apply]
    exact (face2 0 z).trans (bridge_faces T).1
  rw [← assoc,d,assoc,assoc,pull_simplex,pull_simplex,pull_simplex,Equiv.apply_symm_apply]
  refine congrArg ((mixed N 0).σ (0 : Fin 1)) ?_
  refine (congrArg ((mixed N 0).δ (1 : Fin 2)) ((face2 1 z).trans (bridge_faces T).2.1)).trans ?_
  exact face1 1 T

theorem coincide {T U : N _⦋2⦌} (a : (N).δ 0 T = (N).δ 0 U) (b : (N).δ 1 T = (N).δ 1 U)
    (i : Fin 2) : side i ≫ panel T = side i ≫ panel U := by
  apply yonedaEquiv.injective
  fin_cases i
  · exact (borders T).2.2.2.trans ((congrArg ((mixed N 0).σ (0 : Fin 1)) b).trans
      (borders U).2.2.2.symm)
  exact (borders T).2.2.1.trans ((congrArg corner a).trans (borders U).2.2.1.symm)

end GLCFoundations.PairRect
