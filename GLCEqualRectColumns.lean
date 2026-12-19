import GLCEqualRectResult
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

open PairRect (generator K)
local notation "N" => LinearPost.nerve k

theorem tail_edge (x : S _⦋4⦌) :
    S.δ 2 ((apex S 2).app (op ⦋1⦌) x) = S.δ 0 (S.δ 3 (S.δ 0 x)) := by
  change S.map (SimplexCategory.δ (2 : Fin 3)).op (S.map (Cocones.back 1 2).op x) =
    S.map (SimplexCategory.δ (0 : Fin 3)).op (S.map (SimplexCategory.δ (3 : Fin 4)).op
      (S.map (SimplexCategory.δ (0 : Fin 5)).op x))
  rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,
    ← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,← op_comp]
  apply congrArg (fun f : ⦋1⦌ ⟶ ⦋4⦌ => S.map f.op x)
  ext i : 3; fin_cases i <;> rfl

theorem head_edge (x : S _⦋4⦌) :
    (diagram S 1).app (op ⦋1⦌) (S.δ 0 x) = S.δ 0 (S.δ 3 (S.δ 4 x)) := by
  change S.map (front 1 1).op (S.map (SimplexCategory.δ (0 : Fin 5)).op x) =
    S.map (SimplexCategory.δ (0 : Fin 3)).op (S.map (SimplexCategory.δ (3 : Fin 4)).op
      (S.map (SimplexCategory.δ (4 : Fin 5)).op x))
  rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,
    ← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,← op_comp]
  apply congrArg (fun f : ⦋1⦌ ⟶ ⦋4⦌ => S.map f.op x)
  ext i : 3; fin_cases i <;> rfl

/-- The moving edges of the two global comparisons are the
path-bundle projections, separately invertible in the homotopy category. -/
theorem columns {T : Bool → N _⦋3⦌} (p : Steps T)
    (F : K ⟶ mixed N 2) (H : K ⊗ Δ[1] ⟶ mixed N 1)
    (a : ∀ b, F.app _ (generator b) = p.target b)
    (e : ∀ b, (PairRect.leg b ▷ (Δ[1] : SSet.{u+1})) ≫ H =
      foldPanel (S:=mixed N 1) p.source b) (b : Bool) :
    (N).δ 2 (complete F).tip = projected ((N).δ 0 (T b)) ∧
    yonedaEquiv (PairRect.column 1 ≫ H ≫ diagram N 1) = projected (p.rel b) ∧
    IsIso (gen (proj (short12 ((N).δ 0 (T b))))) ∧
    IsIso (gen (proj (short12 (p.rel b)))) := by
  obtain ⟨i,j,r,t⟩ := p.moving b
  refine ⟨?_,?_,r,t⟩
  · have w : (apex N 2).app (op ⦋1⦌) (p.target b) = (complete F).tip :=
      (congrArg ((apex N 2).app _) (a b).symm).trans
        (congrFun (NatTrans.congr_app (complete F).tail _) (generator b))
    rw [← w,tail_edge,i]
  have v : PairRect.column 1 = PairRect.side 1 ≫ (PairRect.leg b ▷ (Δ[1] : SSet.{u+1})) := by
    apply NatTrans.ext
    funext t x
    refine Prod.ext ?_ rfl
    apply ULift.ext
    apply ComposableArrows.ext (fun _ => rfl)
    intro n h; rfl
  rw [v,assoc,← assoc (PairRect.leg b ▷ _) H,e,← assoc,SSet.yonedaEquiv_comp,
    (panel_faces (S:=mixed N 1) p.source b).2.2.1]
  exact (congrArg ((diagram N 1).app (op ⦋1⦌)) (wide 0 (p.source b))).trans
    ((head_edge _).trans j)

end GLCFoundations.EqualRect
