import GLCSpaceBridgeStrict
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

variable {F : J ⥤ Kan.{u}} (z w : Cocone F) (u : z.pt ⟶ w.pt)
  (hu : ∀ j, z.ι.app j ≫ u = w.ι.app j)

def arrows : J ⥤ Over w.pt where
  obj i := Over.mk (w.ι.app i)
  map f := Over.homMk (F.map f) (w.w f)
  map_id i := Over.OverMorphism.ext (F.map_id i)
  map_comp f g := Over.OverMorphism.ext (F.map_comp f g)

def line : shape J ⟶ nerve (Over w.pt) where
  app _ a := a.down ⋙ arrows w
  naturality _ _ _ := rfl

include hu in
def upper (x : ComposableArrows J n) : Patch (Over w.pt) n where
  base := x ⋙ arrows w
  tip := Over.mk u
  toTip i := Over.homMk (z.ι.app (x.obj i)) (hu _)
  law _ _ f := Over.OverMorphism.ext (z.w (x.map f))

include hu in
def upperCap : EndCap (line w) where
  top := ComposableArrows.mk₀ (Over.mk u)
  add a := (upper z w u hu a.down).word
  head := by intro n a;exact Patch.first _
  tail := by intro n a;exact Patch.tip_eq _
  pull := by intro n m f a;exact Patch.pull_word (upper z w u hu a.down) f

abbrev compare (h : ∀ j, z.ι.app j ≫ u = w.ι.app j) : ConeData (diagram F) 1 :=
  (upperCap z w u h).reach (generic w.pt)

include hu
theorem start : (under (diagram F)).δ 1 (compare z w u hu) = coneOf z := by
  refine ((upperCap z w u hu).reach_start (generic w.pt)).trans ?_
  apply ConeData.ext
  · exact simplicialNerveVertices.injective rfl
  apply NatTrans.ext
  funext t a
  change Spaces.nerve.map (Transfer.single t.unop.len).op
    (strict ((upper z w u hu a.down).word ⋙ Over.forget w.pt)) = _
  rw [sent_word]
  rfl

theorem finish : (under (diagram F)).δ 0 (compare z w u hu) = coneOf w :=
  ((upperCap z w u hu).reach_end (generic w.pt)).trans rfl

theorem apex : (compare z w u hu).tip = edge u := by
  let p := extendOver w.pt (ComposableArrows.mk₀ (Over.mk u))
  change Spaces.nerve.map (Transfer.single 0).op (strict p.word) = _
  rw [show Transfer.single 0 = 𝟙 ⦋1⦌ from by ext a : 3;fin_cases a <;> rfl,
    op_id,FunctorToTypes.map_id_apply]
  apply congrArg (@strict Kan.{_} _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  change p.extend (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = 𝟙 _ ≫ u ≫ 𝟙 _
  rw [id_comp,comp_id,Patch.extend,dif_neg (by decide : ¬ (1 : Fin 2).val < 0+1),
    dif_pos (by decide : (0 : Fin 2).val < 0+1)]
  change (𝟙 _ ≫ u) ≫ 𝟙 _ = _
  rw [id_comp,comp_id]

end GLCFoundations.FilteredField.SpaceBridge
