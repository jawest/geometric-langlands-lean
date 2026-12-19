import GLCEqualRectCompare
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

open PairRect (generator K atTime)
def complete (F : K ⟶ mixed S n) : ConeData (F ≫ diagram S n) n where
  cells := F
  tip := (F ≫ apex S n).app _ (generator false)
  base := rfl
  tail := by
    apply PairRect.detect
    intro b
    exact PairRect.common (F ≫ apex S n) b false 0

theorem tip_eq {d : K ⟶ S} (c : ConeData d n) : (complete c.cells).tip = c.tip :=
  congrFun (NatTrans.congr_app c.tail _) (generator false)

theorem drop_tip (F : K ⟶ mixed S 2) (i : Fin 3) :
    (complete (F ≫ reindex S (SimplexCategory.δ i))).tip = S.δ i (complete F).tip :=
  tip_eq ((complete F).pull (SimplexCategory.δ i))

theorem interval_const {V : Type u} (f : (Δ[1] : SSet.{u}) ⟶ Cocones.const V)
    (x y : (Δ[1] : SSet.{u}).obj t) : f.app t x = f.app t y := by
  have e (z : (Δ[1] : SSet.{u}).obj t) : f.app t z =
      f.app (op ⦋1⦌) (ULift.up (𝟙 ⦋1⦌)) := by
    refine Eq.trans ?_ (congrFun (f.naturality z.down.op) (ULift.up (𝟙 ⦋1⦌)))
    change _ = f.app t (ULift.up (z.down ≫ 𝟙 ⦋1⦌))
    rw [comp_id]
    rfl
  exact (e x).trans (e y).symm

theorem apex_fixed (H : K ⊗ Δ[1] ⟶ mixed S 1) :
    H ≫ apex S 1 = Cocones.fixed _ (complete (atTime _ 1 ≫ H)).tip := by
  apply NatTrans.ext
  funext t z
  obtain ⟨x,y⟩ := z
  let g := H ≫ apex S 1
  let l := SimplexCategory.const ⦋0⦌ t.unop 0
  let a := K.map l.op x
  let j : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1] :=
    { app := fun r w => (K.map (SimplexCategory.const r.unop ⦋0⦌ 0).op a,w)
      naturality := by
        intro r s f
        funext w
        refine Prod.ext ?_ rfl
        change _ = K.map f (K.map _ a)
        rw [← FunctorToTypes.map_comp_apply]
        rfl }
  have v (w : (Δ[1] : SSet.{u}).obj t) :
      g.app t (x,w) = (j ≫ g).app (op ⦋0⦌) ((Δ[1] : SSet).map l.op w) := by
    refine (congrFun (g.naturality l.op) (x,w)).symm.trans ?_
    have e : K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a := by
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i : 3;fin_cases i;rfl,
        op_id,FunctorToTypes.map_id_apply]
    exact congrArg (fun z => g.app _ (z,(Δ[1] : SSet).map l.op w)) e.symm
  refine (v y).trans ((interval_const (j ≫ g) _ _).trans
    ((v (stdSimplex.const 1 1 _)).symm.trans ?_))
  exact congrFun (NatTrans.congr_app (complete (atTime _ 1 ≫ H)).tail t) x

end GLCFoundations.EqualRect
