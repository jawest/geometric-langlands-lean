import GLCTailChartClosure
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.TailChart
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open ChartColimit
open FiniteSubcomplex
open CategoryTheory.Limits
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped LinearPost
open LinearPost PathRect
local instance (F : Type) [Field F] : Preadditive (Obj F) := functorCategoryPreadditive
variable {F : Type} [Field F] {A B D : Obj F} (g : A ⟶ D) (h : B ⟶ D)

/-- Strip off the constant path at the projected endpoint. -/
def residual : bundle g ⟶ bundle g := 𝟙 (bundle g) - proj g ≫ PathRect.back g

theorem endpoint_zero (t) (x : (bundle g).obj t) :
    base (((residual g).app t).hom x) = 0 := sub_self (base x)

/-- Carry the based difference through a change of chart, keeping the
start coordinate and adding nothing to the projection. -/
def offset : bundle g ⟶ bundle h where
  app t := ModuleCat.ofHom
    { toFun := fun x =>
        ⟨(0,(((residual g).app t).hom x).val.2),by
          constructor
          · intro s r f l i
            exact (((residual g).app t).hom x).property.1 f l i
          · intro s f
            refine ((((residual g).app t).hom x).property.2 f).trans ?_
            change (g.app s).hom ((A.map f).hom (base _)) = (h.app s).hom ((B.map f).hom 0)
            rw [endpoint_zero,map_zero,map_zero,map_zero,map_zero]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        refine Prod.ext (zero_add _).symm ?_
        exact congrArg (fun a => a.val.2) (map_add ((residual g).app t).hom x y)
      map_smul' := by
        intro c x
        apply Subtype.ext
        refine Prod.ext (smul_zero _).symm ?_
        exact congrArg (fun a => a.val.2) (map_smul ((residual g).app t).hom c x) }
  naturality t s f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact Prod.ext (map_zero (B.map f).hom).symm
      (congrArg (fun a => a.val.2) (component (residual g) f x).symm)

theorem offset_proj : offset g h ≫ proj h = 0 := by
  apply NatTrans.ext
  funext t
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem back_offset : PathRect.back g ≫ offset g h = 0 := by
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine Prod.ext rfl ?_
  have u : PathRect.back g ≫ residual g = 0 := by
    rw [residual,Preadditive.comp_sub,comp_id,← assoc,back_proj,id_comp,sub_self]
  exact congrArg (fun a : A.obj t ⟶ (bundle g).obj t => (ModuleCat.Hom.hom a x).val.2) (NatTrans.congr_app u t)

theorem back_start : PathRect.back g ≫ start g = g := by
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (g.app t).hom ((A.map (𝟙 t)).hom x) = _
  rw [A.map_id]; rfl

theorem offset_start : offset g h ≫ start h = start g - proj g ≫ g := by
  have e : offset g h ≫ start h = residual g ≫ start g := by
    apply NatTrans.ext
    funext t
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  rw [e,residual,Preadditive.sub_comp,id_comp,assoc,back_start]

end GLCFoundations.TailChart
