import GLCEnvelopePerfect
import Mathlib.CategoryTheory.Filtered.Final

/-! Simplicial extension spaces with a strict boundary. The parameter
operator acts on the entire map, with no choice of simplex representatives. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory
open Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical
variable {J : Type u} [SmallCategory J] {F : J ⥤ SSet.{u}} {z : Cocone F}
  {K L X Y Z : SSet.{u}} {i : J}

abbrev cell (t : SimplexCategoryᵒᵖ) : SSet.{u} := SSet.stdSimplex.obj t.unop

def drop (K : SSet.{u}) (t : SimplexCategoryᵒᵖ) : K ⊗ cell t ⟶ K where
  app _ x := x.1
  naturality _ _ _ := rfl

variable (d : L ⟶ K)
abbrev Fill (a : L ⟶ X) (t : SimplexCategoryᵒᵖ) :=
  { x : K ⊗ cell t ⟶ X // (d ▷ cell t) ≫ x = drop L t ≫ a }

def pull {a : L ⟶ X} {s t : SimplexCategoryᵒᵖ} (r : s ⟶ t)
    (x : Fill d a s) : Fill d a t :=
  ⟨(K ◁ SSet.stdSimplex.map r.unop) ≫ x.val,by
    change (L ◁ SSet.stdSimplex.map r.unop) ≫ (d ▷ cell s) ≫ x.val = _
    rw [x.property]
    rfl⟩

def extensions (a : L ⟶ X) : SSet.{u} where
  obj := Fill d a
  map r := pull d r
  map_id t := by
    funext x
    apply Subtype.ext
    change (K ◁ SSet.stdSimplex.map (𝟙 t.unop)) ≫ x.val = x.val
    rw [CategoryTheory.Functor.map_id,MonoidalCategory.whiskerLeft_id,id_comp]
  map_comp r s := by
    funext x
    apply Subtype.ext
    change (K ◁ SSet.stdSimplex.map (s.unop ≫ r.unop)) ≫ x.val =
      (K ◁ SSet.stdSimplex.map s.unop) ≫ (K ◁ SSet.stdSimplex.map r.unop) ≫ x.val
    rw [Functor.map_comp,MonoidalCategory.whiskerLeft_comp,assoc]

def forward {a : L ⟶ X} {b : L ⟶ Y} (f : X ⟶ Y) (p : a ≫ f = b) :
    extensions d a ⟶ extensions d b where
  app _ x := ⟨x.val ≫ f,by rw [← assoc,x.property,assoc,p]⟩
  naturality _ _ _ := by
    funext x
    exact Subtype.ext (assoc _ _ _)

theorem forward_id (a : L ⟶ X) : forward d (𝟙 X) (comp_id a) = 𝟙 _ := by
  apply NatTrans.ext
  funext _ x
  exact Subtype.ext (comp_id x.val)

theorem forward_comp {a : L ⟶ X} {b : L ⟶ Y} {c : L ⟶ Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (p : a ≫ f = b) (q : b ≫ g = c) (r : a ≫ h = c) (e : f ≫ g = h) :
    forward d f p ≫ forward d g q = forward d h r := by
  apply NatTrans.ext
  funext _ x
  apply Subtype.ext
  change (x.val ≫ f) ≫ g = x.val ≫ h
  rw [assoc,e]

end GLCFoundations.FilteredField.RelativeStage
