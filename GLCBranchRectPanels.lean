import GLCBranchRectEdges
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.BranchRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {J : Type}
open WalkingParallelFamily (one zero)

open PairRect (atTime side)
open EqualRect (panel_faces foldPanel)
variable (a : S _⦋0⦌) (w : S _⦋1⦌) (P : J → S _⦋2⦌)

def upright (x : WalkingParallelFamily J) : Δ[1] ⟶ S :=
  WalkingParallelFamily.casesOn x (pin a) (yonedaEquiv.symm w)

def panel (i : J) := foldPanel (fun _ => P i) false

theorem attach (l : ∀ i, S.δ 1 (S.δ 1 (P i)) = a) (r : ∀ i, S.δ 0 (P i) = w) :
    Compatible (upright a w) (panel P) := by
  intro i j t y
  suffices side j ≫ panel P i = upright a w (endpt j) from
    congrFun (NatTrans.congr_app this t) y
  apply yonedaEquiv.injective
  obtain ⟨_,_,h,b⟩ := panel_faces (fun _ => P i) false
  fin_cases j
  · refine b.trans ((congrArg (S.σ 0) (l i)).trans ?_)
    change _ = yonedaEquiv (pin a)
    unfold pin
    rw [pull_simplex,Equiv.apply_symm_apply];rfl
  exact h.trans ((r i).trans (Equiv.apply_symm_apply _ _).symm)

theorem at_generator (H : K J ⊗ Δ[1] ⟶ S) (i : J) (j : Fin 2) :
    (atTime _ j ≫ H).app _ (generator i) =
      yonedaEquiv (atTime _ j ≫ (leg i ▷ (Δ[1] : SSet.{u})) ≫ H) := by
  let x : (Δ[1] : SSet.{u}) _⦋1⦌ := ULift.up (𝟙 ⦋1⦌)
  have v : (leg i).app _ x = generator i :=
    (SSet.yonedaEquiv (X := K.{u} J) (n := ⦋1⦌)).apply_symm_apply (generator i)
  exact congrArg (fun z => H.app _ (z,stdSimplex.const 1 j _)) v.symm

theorem at_left (e : Compatible (upright a w) (panel P)) (j : Fin 2) :
    (atTime _ j ≫ paste _ _ e).app (op ⦋0⦌) (node zero _) = a := by
  change (pin a).app _ (stdSimplex.const 1 j (op ⦋0⦌)) = _
  rw [pin_eval,show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i : 3;fin_cases i;rfl,
    op_id,FunctorToTypes.map_id_apply]

theorem at_right (e : Compatible (upright a w) (panel P)) (j : Fin 2) :
    (atTime _ j ≫ paste _ _ e).app (op ⦋0⦌) (node one _) = S.δ (if j = 0 then 1 else 0) w := by
  change S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op w = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ j =
    SimplexCategory.δ (if j = 0 then (1 : Fin 2) else 0) from by
      ext i : 3; fin_cases i; fin_cases j <;> rfl];rfl

end GLCFoundations.BranchRect
