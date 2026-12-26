import GLCStageSections
import Mathlib.CategoryTheory.Category.Preorder

/-! An explicit choice of transitions between varying fibers. At each strict
increase we observe at the source and extend at the target. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FilteredField.Stage
open scoped Classical
variable {J : Type u} [PartialOrder J] {C : Type v} [Category.{w} C]
  (F : J ⥤ C) (X : J → C) (r : ∀ i, X i ⟶ F.obj i)
  (s : ∀ i, F.obj i ⟶ X i) (hs : ∀ i, s i ≫ r i = 𝟙 _)

def transition {i j : J} (a : i ⟶ j) : X i ⟶ X j :=
  if h : i = j then eqToHom (congrArg X h) else r i ≫ F.map a ≫ s j

theorem stay (i : J) : transition F X r s (𝟙 i) = 𝟙 _ := by
  simp [transition]

def stages (hs : ∀ i, s i ≫ r i = 𝟙 _) : J ⥤ C where
  obj := X
  map := transition F X r s
  map_id := stay F X r s
  map_comp := by
    intro i j k a b
    by_cases h : i = j
    · subst j
      rw [Subsingleton.elim a (𝟙 i),id_comp,stay,id_comp]
    by_cases g : j = k
    · subst k
      rw [Subsingleton.elim b (𝟙 j),comp_id,stay,comp_id]
    have d : i ≠ k := (lt_of_le_of_ne (leOfHom a) h).trans_le (leOfHom b) |>.ne
    simp only [transition,dif_neg h,dif_neg g,dif_neg d,F.map_comp,assoc]
    rw [← assoc (s j),hs,id_comp]

def projection (hs : ∀ i, s i ≫ r i = 𝟙 _) : stages F X r s hs ⟶ F where
  app := r
  naturality := by
    intro i j a
    change transition F X r s a ≫ r j = r i ≫ F.map a
    by_cases h : i = j
    · subst j
      rw [Subsingleton.elim a (𝟙 i),stay,id_comp,F.map_id,comp_id]
    rw [transition,dif_neg h,assoc,assoc,hs,comp_id]

theorem factors [NoMaxOrder J] (hs : ∀ i, s i ≫ r i = 𝟙 _) :
    EventuallyFactors (projection F X r s hs) := by
  intro i
  obtain ⟨j,h⟩ := exists_gt i
  refine ⟨j,homOfLE h.le,F.map (homOfLE h.le) ≫ s j,?_⟩
  exact dif_neg h.ne

def universal [NoMaxOrder J] (hs : ∀ i, s i ≫ r i = 𝟙 _)
    {c : Cocone F} (hc : IsColimit c) :
    IsColimit (through (projection F X r s hs) c) :=
  transfer _ s hs (factors F X r s hs) hc

end GLCFoundations.FilteredField.Stage
