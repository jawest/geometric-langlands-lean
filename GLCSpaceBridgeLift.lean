import GLCSpaceBridgePrepend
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
variable {K L S : SSet.{u+1}} {r : K ⟶ L} (c : EndCap r) {d : L ⟶ S}
variable (z : ConeData d n)

theorem parameter (g : ⦋m⦌ ⟶ ⦋n⦌) :
    prepend c (z.pull g) = (prepend c z).pull (Span.shift g) := by
  apply ConeData.ext
  · change S.map (both (𝟙 ⦋0⦌) g).op _ = _
    rw [both_zero];rfl
  apply NatTrans.ext
  funext t x
  change S.map (reassoc t.unop.len m).op (S.map (both (𝟙 ⦋t.unop.len+1⦌) g).op
    (z.cells.app _ (c.add (n := t.unop.len) x))) =
      S.map (both (𝟙 ⦋t.unop.len⦌) (Span.shift g)).op (S.map (reassoc _ n).op _)
  rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,
    ← op_comp,← op_comp,reassoc_pull,Right.extend_id]

/-- A single map into the slice, for all target cocones and all their
higher simplices, with no strictness assumption on them. -/
def lift (d : L ⟶ S) :
    under d ⟶ (Cylinder.slice (X := under (r ≫ d)) (c.baseCone d) : SSet) where
  app t x := ⟨prepend c (n := t.unop.len) x,by
    change ConeData.pull (SimplexCategory.const ⦋0⦌ ⦋t.unop.len+1⦌ 0) _ = _
    rw [show SimplexCategory.const ⦋0⦌ ⦋t.unop.len+1⦌ 0 = front 0 t.unop.len
      from by ext i : 3;fin_cases i;rfl]
    exact lead _ _⟩
  naturality t s f := by
    funext x
    exact Subtype.ext (parameter c x (Right.arr f.unop))

theorem lift_out (d : L ⟶ S) :
    lift c d ≫ Cylinder.out _ = Cocones.restrict r rfl := by
  apply NatTrans.ext
  funext t x
  change ConeData.pull (SimplexCategory.δ 0) (prepend c (n := t.unop.len) x) = _
  rw [show SimplexCategory.δ (0 : Fin (t.unop.len+2)) = back 0 t.unop.len from by
    ext i : 3
    change Fin.succAbove 0 i = _
    rw [Fin.succAbove_zero]
    apply Fin.ext
    change i.val+1 = 0+1+i.val
    omega]
  exact drop _ _

end GLCFoundations.FilteredField.SpaceBridge
