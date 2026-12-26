import GLCRelativeStageSpace

/-! The boundary starts at i. A stage in Under i records its actual
transport arrow, including when the index has parallel arrows. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory
open Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical
variable {J : Type u} [SmallCategory J] {F : J ⥤ SSet.{u}} {z : Cocone F}
  {K L X Y Z : SSet.{u}} {i : J}

variable (d : L ⟶ K) (g : L ⟶ F.obj i)
abbrev boundary (r : Under i) := g ≫ F.map r.hom

theorem boundary_step {r s : Under i} (p : r ⟶ s) :
    boundary g r ≫ F.map p.right = boundary g s := by
  rw [boundary,assoc,← F.map_comp,Under.w]

def stages : Under i ⥤ SSet.{u} where
  obj r := extensions d (boundary g r)
  map p := forward d (F.map p.right) (boundary_step g p)
  map_id r := by
    apply NatTrans.ext
    funext _ x
    apply Subtype.ext
    change x.val ≫ F.map (𝟙 r.right) = x.val
    exact (congrArg (x.val ≫ ·) (F.map_id r.right)).trans (comp_id _)
  map_comp p q := (forward_comp d _ _ _ (F.map_comp p.right q.right).symm).symm

theorem leg (z : Cocone F) (r : Under i) :
    boundary g r ≫ z.ι.app r.right = g ≫ z.ι.app i := by
  rw [boundary,assoc]
  exact congrArg (g ≫ ·) (z.w r.hom)

def cone (z : Cocone F) : Cocone (stages d g) where
  pt := extensions d (g ≫ z.ι.app i)
  ι := {
    app r := forward d (z.ι.app r.right) (leg g z r)
    naturality := by
      intro r s p
      change _ = _ ≫ 𝟙 _
      rw [comp_id]
      exact forward_comp d (boundary_step g p) (leg g z s) (leg g z r) (z.w p.right) }

theorem arrow {r s : Under i} (p : r ⟶ s) (t : SimplexCategoryᵒᵖ) (x : Fill d (boundary g r) t) :
    (((stages d g).map p).app t x).val = x.val ≫ F.map p.right := rfl

theorem include_at (z : Cocone F) (r : Under i) (t : SimplexCategoryᵒᵖ)
    (x : Fill d (boundary g r) t) :
    (((cone d g z).ι.app r).app t x).val = x.val ≫ z.ι.app r.right := rfl

end GLCFoundations.FilteredField.RelativeStage
