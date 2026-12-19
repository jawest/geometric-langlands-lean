import GLCLegsOld
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Legs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

abbrev whole : I.{u+1}.Subcomplex := ⊤

def origin : I.{u+1}.Subcomplex where
  obj t x := x.down = SimplexCategory.const _ _ 0
  map φ _ h := by
    change φ.unop ≫ _ = _
    rw [h]
    rfl

def first : (origin.{u} : SSet) _⦋0⦌ := ⟨ULift.up (SimplexCategory.const _ _ 0),rfl⟩
def last : I.{u+1} _⦋0⦌ := ULift.up (SimplexCategory.const _ _ 1)

def arrowCap : EndCap (𝟙 (whole.{u} : SSet)) where
  top := ⟨last,trivial⟩
  add a := ⟨ULift.up (Right.extend a.val.down ≫ crush 1 0),trivial⟩
  head := by
    intro n a
    apply Subtype.ext
    apply ULift.ext
    change Right.initial n ≫ Right.extend a.val.down ≫ crush 1 0 = a.val.down
    have e : Right.initial n ≫ Right.extend a.val.down = a.val.down ≫ front 1 0 := by
      ext i : 3
      exact Right.extend_old a.val.down i
    rw [← Category.assoc,e,Category.assoc,front_crush,comp_id]
  tail := by
    intro n a
    apply Subtype.ext
    apply ULift.ext
    change Right.tip n ≫ Right.extend a.val.down ≫ crush 1 0 = _
    have e : Right.tip n ≫ Right.extend a.val.down = back 1 0 := by
      ext i : 3
      fin_cases i
      exact Right.extend_tip a.val.down
    rw [← Category.assoc,e,back_crush]
    rfl
  pull := by
    intro n m f a
    apply Subtype.ext
    apply ULift.ext
    change Right.extend (f ≫ a.val.down) ≫ crush 1 0 = _
    rw [Right.extend_comp,Category.assoc]
    rfl

variable (p : X _⦋1⦌) (f : X ⟶ S)
abbrev D := SSet.yonedaEquiv.symm p
abbrev cone : ConeData (D p ≫ f) 0 := Spaces.applyCone f (lastCone (D p))

theorem first_leg : (seen origin (cone p f)).cells =
    Assembly.constant _ (X:=mixed S 0) (f.app _ p) := by
  let m := (seen origin (cone p f)).cells
  have h : m.app _ first = f.app _ p := by
    apply congrArg (f.app (op ⦋1⦌))
    change X.map (both (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).op
      (X.map (crush 1 0).op (SSet.yonedaEquiv (SSet.yonedaEquiv.symm p))) = p
    rw [Equiv.apply_symm_apply,← FunctorToTypes.map_comp_apply,← op_comp,
      show both (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌) ≫ crush 1 0 = 𝟙 ⦋1⦌ from by
        ext i : 3; fin_cases i <;> rfl,op_id,FunctorToTypes.map_id_apply]
  apply NatTrans.ext
  funext t x
  have hz : x = Cylinder.point (X:=(origin : SSet)) first t :=
    Subtype.ext (ULift.ext _ _ x.property)
  rw [hz]
  exact (Assembly.point_map m first t).trans (congrArg (fun v => Cylinder.point v t) h)

theorem last_leg : (cone p f).cells.app _ last = f.app _ (X.σ 0 (X.δ 0 p)) := by
  apply congrArg (f.app (op ⦋1⦌))
  change X.map (both (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op
    (X.map (crush 1 0).op (SSet.yonedaEquiv (SSet.yonedaEquiv.symm p))) =
    X.map (SimplexCategory.σ (0 : Fin 1)).op (X.map (SimplexCategory.δ (0 : Fin 2)).op p)
  rw [Equiv.apply_symm_apply,← FunctorToTypes.map_comp_apply,← op_comp,
    ← FunctorToTypes.map_comp_apply,← op_comp]
  rw [show both (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌) ≫ crush 1 0 =
    SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) from by ext i : 3; fin_cases i <;> rfl]

theorem arrow_tip : (cone p f).tip = f.app _ (X.δ 0 p) := by
  apply congrArg (f.app (op ⦋0⦌))
  refine (lastCone_vertex (D p)).trans ?_
  unfold D
  rw [Equiv.apply_symm_apply,show SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ (0 : Fin 2) from by ext i : 3; fin_cases i; rfl]
  rfl

end GLCFoundations.FilteredField.Legs
