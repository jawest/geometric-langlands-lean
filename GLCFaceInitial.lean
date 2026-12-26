import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-! Recover every compatible section from its value at an initial shape. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w t
namespace GLCFoundations.FilteredField.FaceSections
variable {J : Type u} [Category.{v} J] {C : Type w} [Category.{t} C] {X : J ⥤ C}
  {Y : C} {i : J} (o : IsInitial i)

def spread (s : Y ⟶ X.obj i) : (Functor.const J).obj Y ⟶ X where
  app j := s ≫ X.map (o.to j)
  naturality j k a := by
    change 𝟙 Y ≫ _ = _
    rw [id_comp,assoc,← X.map_comp,o.hom_ext (o.to j ≫ a) (o.to k)]

theorem recover (s : (Functor.const J).obj Y ⟶ X) :
    spread o (s.app i) = s := by
  ext j
  exact (s.naturality (o.to j)).symm.trans (id_comp _)

theorem root (s : Y ⟶ X.obj i) : (spread o s).app i = s := by
  change s ≫ X.map (o.to i) = s
  rw [o.hom_ext (o.to i) (𝟙 _),X.map_id,comp_id]

variable (r : X ⟶ (Functor.const J).obj Y)
include o in
theorem split_iff :
    (∃ s, s ≫ r = 𝟙 _) ↔ (∃ t, t ≫ r.app i = 𝟙 _) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s.app i,NatTrans.congr_app h i⟩
  rintro ⟨t,h⟩
  refine ⟨spread o t,?_⟩
  ext j
  change (t ≫ X.map (o.to j)) ≫ r.app j = 𝟙 Y
  rw [assoc,r.naturality]
  change t ≫ r.app i ≫ 𝟙 Y = _
  erw [comp_id,h]
  rfl

/-- A pair of restrictions agreeing on an intersection forces that intersection's section. -/
theorem intersection {A B D E : C} (a : A ⟶ B) (b : A ⟶ D)
    (c : B ⟶ E) (d : D ⟶ E) (comm : a ≫ c = b ≫ d)
    (s : Y ⟶ A) : (s ≫ a) ≫ c = (s ≫ b) ≫ d := by
  rw [assoc,comm,assoc]

end GLCFoundations.FilteredField.FaceSections
