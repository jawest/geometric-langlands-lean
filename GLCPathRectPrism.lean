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

open SSet (stdSimplex yonedaEquiv)

def splitMiddle (i : Fin 3) (j : Fin 2) : Fin 4 :=
  if i = 0 then 0 else if i = 2 then 3 else if j = 0 then 1 else 2

theorem split_mono : ∀ (i i' : Fin 3) (j j' : Fin 2), i ≤ i' → j ≤ j' →
    splitMiddle i j ≤ splitMiddle i' j' := by decide

/-- Collapse the two stationary vertical sides of the prism. -/
def squeeze : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[3] where
  app _ x := stdSimplex.objMk
    ⟨fun i => splitMiddle (x.1.down.toOrderHom i) (x.2.down.toOrderHom i),
      fun _ _ h => split_mono _ _ _ _ (x.1.down.toOrderHom.monotone h)
        (x.2.down.toOrderHom.monotone h)⟩
  naturality _ _ _ := rfl

def time (i : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1] where
  app t x := (x,stdSimplex.const 1 i t)
  naturality _ _ _ := rfl

def vertical (i : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1] where
  app t x := (stdSimplex.const 2 i t,x)
  naturality _ _ _ := rfl

theorem bottom : time 0 ≫ squeeze.{u} = stdSimplex.map (SimplexCategory.δ (2 : Fin 4)) := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

theorem top : time 1 ≫ squeeze.{u} = stdSimplex.map (SimplexCategory.δ (1 : Fin 4)) := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

theorem middle : vertical 1 ≫ squeeze.{u} =
    stdSimplex.map (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

theorem stationary (i : Fin 3) (h : i ≠ 1) :
    vertical i ≫ squeeze.{u} =
      stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋3⦌ (splitMiddle i 0)) := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim

theorem proj_iso (g : Y ⟶ Z) : IsIso (gen (proj g)) := by
  refine ⟨gen (back g),?_,?_⟩
  · rw [← gen_comp,← gen_id]
    exact (gen_eq (shrink g) _ _ (deformation g).1 (deformation g).2.1).symm
  rw [← gen_comp,back_proj,gen_id]

end GLCFoundations.PathRect
