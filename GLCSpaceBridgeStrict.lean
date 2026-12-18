import GLCSpaceBridgePatch
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

variable {F : J ⥤ Kan.{u}}

theorem reindex (a : ComposableArrows Kan.{u} n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Spaces.nerve.map f.op (strict a) = strict ((nerve Kan.{u}).map f.op a) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
  rw [eqToHom_refl,Category.comp_id]
  rfl

def diagram (F : J ⥤ Kan.{u}) : shape J ⟶ Spaces.nerve.{u} where
  app _ a := strict (a.down ⋙ F)
  naturality _ _ f := funext (fun x => (reindex (x.down ⋙ F) (Right.arr f.unop)).symm)

def append (z : Cocone F) (x : ComposableArrows J n) : Patch Kan.{u} n where
  base := x ⋙ F
  tip := z.pt
  toTip i := z.ι.app (x.obj i)
  law _ _ f := z.w (x.map f)

def cap (z : Cocone F) : EndCap (diagram F) where
  top := Right.point z.pt
  add a := strict (append z a.down).word
  head := by intro n a;rw [reindex,Patch.first];rfl
  tail := by intro n a;rw [reindex,Patch.tip_eq];exact simplicialNerveVertices.injective rfl
  pull := by intro n m f a;rw [reindex,← Patch.pull_word];rfl

abbrev coneOf (z : Cocone F) : ConeData (diagram F) 0 := (cap z).baseCone (𝟙 _)

variable (Y : Kan.{u})
def project : nerve (Over Y) ⟶ Spaces.nerve.{u} where
  app _ a := strict (a ⋙ Over.forget Y)
  naturality _ _ f := funext (fun x => (reindex (x ⋙ Over.forget Y) (Right.arr f.unop)).symm)

def extendOver (x : ComposableArrows (Over Y) n) : Patch Kan.{u} n where
  base := x ⋙ Over.forget Y
  tip := Y
  toTip i := (x.obj i).hom
  law _ _ f := Over.w (x.map f)

def capOver : EndCap (project Y) where
  top := Right.point Y
  add a := strict (extendOver Y a).word
  head := by intro n a;rw [reindex,Patch.first];rfl
  tail := by intro n a;rw [reindex,Patch.tip_eq];exact simplicialNerveVertices.injective rfl
  pull := by intro n m f a;rw [reindex,← Patch.pull_word];rfl

abbrev generic := (capOver Y).baseCone (𝟙 _)

end GLCFoundations.FilteredField.SpaceBridge
