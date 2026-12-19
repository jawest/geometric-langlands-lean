import GLCPairRectTest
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

open PairRect (K generator paste paste_eval side wedge wedge_faces atTime)
variable (P : Bool → S _⦋2⦌)

def foldPanel (b : Bool) : Δ[1] ⊗ Δ[1] ⟶ S :=
  wedge ≫ yonedaEquiv.symm (P b)

theorem panel_faces (b : Bool) :
    yonedaEquiv (atTime _ 0 ≫ foldPanel P b) = S.δ 2 (P b) ∧
    yonedaEquiv (atTime _ 1 ≫ foldPanel P b) = S.δ 1 (P b) ∧
    yonedaEquiv (side 1 ≫ foldPanel P b) = S.δ 0 (P b) ∧
    yonedaEquiv (side 0 ≫ foldPanel P b) = S.σ 0 (S.δ 1 (S.δ 1 (P b))) := by
  unfold foldPanel
  obtain ⟨a,b,c,d⟩ := wedge_faces.{u}
  refine ⟨?_,?_,?_,?_⟩
  · rw [← assoc,a,pull_simplex,Equiv.apply_symm_apply]; rfl
  · rw [← assoc,b,pull_simplex,Equiv.apply_symm_apply]; rfl
  · rw [← assoc,c,pull_simplex,Equiv.apply_symm_apply]; rfl
  rw [← assoc,d,assoc,assoc,pull_simplex,pull_simplex,pull_simplex,Equiv.apply_symm_apply]; rfl

def Fits : Prop := ∀ b a, S.δ 0 (P b) = S.δ 0 (P a) ∧
  S.δ 1 (S.δ 1 (P b)) = S.δ 1 (S.δ 1 (P a))

theorem agree (e : Fits P) (b a : Bool) (i : Fin 2) :
    side i ≫ foldPanel P b = side i ≫ foldPanel P a := by
  apply yonedaEquiv.injective
  fin_cases i
  · exact (panel_faces P b).2.2.2.trans ((congrArg (S.σ 0) (e b a).2).trans
      (panel_faces P a).2.2.2.symm)
  exact (panel_faces P b).2.2.1.trans ((e b a).1.trans (panel_faces P a).2.2.1.symm)

def sweep (e : Fits P) : K ⊗ Δ[1] ⟶ S :=
  paste (foldPanel P) fun b a i t y => congrFun (NatTrans.congr_app (agree P e b a i) t) y

theorem on_edge (e : Fits P) (b : Bool) (i : Fin 2) :
    (atTime _ i ≫ sweep P e).app _ (generator b) =
      yonedaEquiv (atTime _ i ≫ foldPanel P b) := by
  let x : (Δ[1] : SSet.{u}) _⦋1⦌ := ULift.up (𝟙 ⦋1⦌)
  have v : (PairRect.leg b).app _ x = generator b :=
    (SSet.yonedaEquiv (X := K.{u}) (n := ⦋1⦌)).apply_symm_apply (generator b)
  change (sweep P e).app _ (generator b,stdSimplex.const 1 i _) = _
  refine (congrArg (fun w => (sweep P e).app _ (w,stdSimplex.const 1 i _)) v.symm).trans ?_
  exact paste_eval (foldPanel P) (fun l r i s z =>
    congrFun (NatTrans.congr_app (agree P e l r i) s) z) b x (stdSimplex.const 1 i _)

end GLCFoundations.EqualRect
