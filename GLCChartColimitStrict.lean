import GLCChartColimitFamily
import GLCChartColimitCorner
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped LinearPost
open LinearPost
variable {F : Type} [Field F] {J : Type}
local notation "N" => LinearPost.nerve F
variable {T : BranchRect.Input J (LinearPost.nerve F)} (p : BranchRect.Steps T)
open CategoryTheory.Limits
open SimplicialCategory
variable {n m : ℕ}

def model : Index J ⥤ Obj F :=
  WithTerminal.lift (parallelFamily p.j) (fun i => p.fork.ι.app i) (fun _ _ f => p.fork.w f)

def ordinary : Cocone (model p) where
  pt := p.D
  ι :=
    { app := fun i => (model p).map ((finalPoint J).from i) ≫ p.h
      naturality := by
        intro i j f
        change _ ≫ _ ≫ _ = _ ≫ 𝟙 _
        rw [← assoc,← Functor.map_comp,(finalPoint J).hom_ext (f ≫ _) _,comp_id] }

theorem on_top : (ordinary p).ι.app (top J) = p.h := by
  change 𝟙 p.C ≫ p.h = _
  exact id_comp _

theorem on_line (i : J) : (model p).map (line i) = p.j i := rfl

theorem strict_map (a : ComposableArrows (Obj F) n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (N).map f.op (strict a) = strict ((CategoryTheory.nerve (Obj F)).map f.op a) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
  rw [eqToHom_refl,Category.comp_id]
  rfl

def strictD : shape (Index J) ⟶ N where
  app _ a := strict (a.down ⋙ model p)
  naturality _ _ f := funext (fun x => (strict_map (x.down ⋙ model p) (Right.arr f.unop)).symm)

def tile (x : ComposableArrows (Index J) n) : Patch (Obj F) n where
  base := x ⋙ model p
  tip := p.D
  toTip i := (ordinary p).ι.app (x.obj i)
  law _ _ f := (ordinary p).w (x.map f)

def extension : EndCap (strictD p) where
  top := CoherentNerve.vertex p.D
  add a := strict (tile p a.down).word
  head := by
    intro n a
    rw [strict_map,Patch.first];rfl
  tail := by
    intro n a
    rw [strict_map,Patch.tip_eq]
    exact simplicialNerveVertices.injective rfl
  pull := by
    intro n m f a
    rw [strict_map,← Patch.pull_word]
    rfl

abbrev cone : ConeData (strictD p) 0 := (extension p).baseCone (𝟙 _)

theorem leg : (cone p).cells.app _ (FilteredField.vertex (top J)) = edge p.h := by
  change (N).map (FieldStages.Weights.Telescope.Idem.Transfer.single 0).op (strict (tile p (ComposableArrows.mk₀ (top J))).word) = _
  rw [show FieldStages.Weights.Telescope.Idem.Transfer.single 0 = 𝟙 ⦋1⦌ from by
    ext i : 3;fin_cases i <;> rfl,op_id,FunctorToTypes.map_id_apply]
  apply congrArg (@strict (Obj F) _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl,id_comp,comp_id]
  change (𝟙 _ ≫ (ordinary p).ι.app (top J)) ≫ 𝟙 _ = _
  rw [id_comp,comp_id,on_top]
  rfl

end GLCFoundations.ChartColimit
