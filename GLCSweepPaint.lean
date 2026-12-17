import GLCSweepColor
/-! # A genuine coherent two-simplex with additional path data -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
namespace Detector
variable {p q : ℕ} {i i' : V.{u} p} {j j' : V.{u} 2} {t s : SimplexCategoryᵒᵖ}
variable {k : Type u} [Field k] (T X : Ch k)
abbrev Vals := mappingModule k (model X) T
variable (z : (Vals T X) _⦋2⦌) (h : ((Vals T X).δ 0).hom z = 0)

def painted (d : StringOf X p) (a : (cross i j).obj t) : (M T X (atStage X d i)).obj t :=
  ((BK.strictCone T X).π.app (op (atStage X d i))).app t ((BK.whole T X).map (paint a).op z)

theorem painted_map (d : StringOf X p) (a : (cross i j).obj t) (θ : t ⟶ s) :
    painted T X z d ((cross i j).map θ a) =
      ((M T X (atStage X d i)).map θ).hom (painted T X z d a) := by
  let f := (BK.strictCone T X).π.app (op (atStage X d i))
  exact (congrArg (f.app s) (FunctorToTypes.map_comp_apply (BK.whole T X) (paint a).op θ z)).trans
    (FunctorToTypes.naturality _ _ f θ ((BK.whole T X).map (paint a).op z))

include h in
theorem vanish (a : (cross i j).obj t) (e : ∀ r, v p 0 ∈ (a.obj r).I) :
    ((Vals T X).map (paint a).op).hom z = 0 := by
  obtain ⟨θ,f⟩ := paint_zero a e
  rw [f,op_comp,CategoryTheory.Functor.map_comp,ModuleCat.hom_comp,LinearMap.comp_apply]
  change ((Vals T X).map θ.op).hom (((Vals T X).δ 0).hom z) = _
  rw [h,map_zero]

include h in
theorem painted_tail (d : StringOf X p) (a : (cross i j).obj t)
    (b : (paths (R p j) (R p j')).obj t) :
    painted T X z d (Right.join a b) = painted T X z d a := by
  unfold painted
  by_cases e : j.down = 0
  · have u : j = ULift.up 0 := ULift.ext _ _ e
    subst j
    exact congrArg (((BK.strictCone T X).π.app (op (atStage X d i))).app t)
      ((vanish T X z h (Right.join a b) (fun r => .inl (a.obj r).right)).trans
        (vanish T X z h a (fun r => (a.obj r).right)).symm)
  rw [paint_tail a b e]

def recipe (h : ((Vals T X).δ 0).hom z = 0) : Recipe T X 2 where
  map d i j := {
    app _ a := painted T X z d a
    naturality _ _ θ := by funext a; exact painted_map T X z d a θ }
  before := by
    intro p d i i' j t b a
    dsimp only [painted]
    rw [paint_base]
    exact (congrFun (NatTrans.congr_app ((BK.strictCone T X).w (arrow X d b).op) t)
      ((BK.whole T X).map (paint a).op z)).symm
  after := by
    intro p d i j j' t a b
    exact painted_tail T X z h d a b

include h in
theorem compatible : Compatible T X (recipe T X z h) (recipe T X z h) (𝟙 ⦋2⦌) := by
  intro p q d f i j t a
  change painted T X z (res X d f) a = painted T X z d (sendBoth f (𝟙 _) a)
  rw [painted,painted,paint_send]; rfl

def test (h : ((Vals T X).δ 0).hom z = 0) := build T X _ (compatible T X z h)
include h in
theorem read_test (d : StringOf X p) (a : (cross i j).obj t) :
    read T X (test T X z h) d a = painted T X z d a :=
  read_build T X _ d (compatible T X z h) a

end Detector
end GLCFoundations.FieldStages.Weights.Sweep
