import GLCRayEdges
import GLCRayInitial
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Ray
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
open Straight
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {D E : ℕ ⥤ SSet.{u}}

open scoped FieldStages.Weights LinearPost
open LinearPost CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights (Ch ambient)
open FieldStages.Weights.Telescope
open SimplicialModule (underlying underlyingMap)
variable {F : Type} [Field F] (A : Ch F) (d : naturals ⟶ ambient F)
open PathRect (bundle start proj)
local instance (F : Type) [Field F] : Preadditive (Obj F) := functorCategoryPreadditive

abbrev store (i : ℕ) := (data_exists A d i).choose
abbrev object (i : ℕ) := bundle (legAt A d i)
abbrev link (i : ℕ) : object A d i ⟶ object A d (i+1) :=
  stepMap (legAt A d i) (legAt A d (i+1)) (store A d i)

theorem project (i) : link A d i ≫ proj (legAt A d (i+1)) =
    proj (legAt A d i) ≫ advance A d i := by
  unfold link stepMap
  rw [Preadditive.add_comp,TailChart.offset_proj,add_zero,Category.assoc]
  exact congrArg (fun a => proj (legAt A d i) ≫ a) (data_exists A d i).choose_spec.1

theorem commute (i) : link A d i ≫ start (legAt A d (i+1)) = start (legAt A d i) := by
  have e : store A d i ≫ start (legAt A d (i+1)) = legAt A d i :=
    (data_exists A d i).choose_spec.2.1
  unfold link stepMap
  rw [Preadditive.add_comp,TailChart.offset_start,Category.assoc,e,add_sub_cancel]

abbrev models := Functor.ofSequence (X:=object A d) (link A d)

def cone : Cocone (models A d) where
  pt := goal A d
  ι := NatTrans.ofSequence (fun i => start (legAt A d i)) (by
    intro n
    change (models A d).map _ ≫ start _ = start _ ≫ 𝟙 _
    unfold models
    rw [Functor.ofSequence_map_homOfLE_succ,commute,comp_id])

def forget (F : Type) [Field F] : Obj F ⥤ Kan.{0} where
  obj := (forgetLinear F).obj
  map f := underlyingMap f
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev kanCone := (forget F).mapCocone (cone A d)
abbrev ESeq := (models A d ⋙ forget F) ⋙ erase
abbrev DSeq := original (Coherent.stepMap d) A

theorem east (i) : step (ESeq A d) i = underlyingMap (link A d i) := by
  change underlyingMap ((models A d).map (homOfLE (Nat.le_succ i))) = _
  unfold models
  rw [Functor.ofSequence_map_homOfLE_succ]

def projection : ESeq A d ⟶ DSeq A d :=
  NatTrans.ofSequence (fun i => underlyingMap (proj (legAt A d i))) (by
    intro i
    change step (ESeq A d) i ≫ _ = _ ≫ step (original (Coherent.stepMap d) A) i
    rw [east,step_value]
    exact congrArg (fun v => underlyingMap v) (project A d i))

def splitting : Split (DSeq A d) (ESeq A d) where
  p := projection A d
  s i := underlyingMap (PathRect.back (legAt A d i))
  back _ := rfl
  h i := film (PathRect.shrink (legAt A d i))
  init i := endpoint_film _ 0 _ (PathRect.deformation (legAt A d i)).1
  last i := endpoint_film _ 1 _ (PathRect.deformation (legAt A d i)).2.1
  over _ := rfl

end GLCFoundations.Spaces.Ray
