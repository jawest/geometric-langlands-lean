import GLCStageSections
import Mathlib.CategoryTheory.Limits.HasLimits

/-! Maps over one observation become canonical on colimits as soon as each
target transition eventually factors through the observation. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w w'
namespace GLCFoundations.FilteredField.Stage
variable {J : Type u} [Category.{v} J] {C : Type w} [Category.{w'} C]
  {E G F : J ⥤ C} {r : E ⟶ F} {s : G ⟶ F}

theorem equal_legs (e : EventuallyFactors s) {a b : E ⟶ G} (h : a ≫ s = b ≫ s)
    (d : Cocone G) (i : J) : a.app i ≫ d.ι.app i = b.app i ≫ d.ι.app i := by
  obtain ⟨j,f,t,w⟩ := e i
  have q : a.app i ≫ s.app i = b.app i ≫ s.app i := NatTrans.congr_app h i
  rw [← d.w f,w,assoc (s.app i),← assoc (a.app i),← assoc (b.app i),q]

theorem colim_unique [HasColimit E] [HasColimit G] (e : EventuallyFactors s)
    {a b : E ⟶ G} (h : a ≫ s = b ≫ s) : colimMap a = colimMap b := by
  apply colimit.hom_ext
  intro i
  rw [ι_colimMap,ι_colimMap]
  exact equal_legs e h (colimit.cocone G) i

theorem colim_inverse [HasColimit E] [HasColimit G] (e : EventuallyFactors r)
    {a : E ⟶ G} {b : G ⟶ E} (h : a ≫ s = r) (k : b ≫ r = s) :
    colimMap a ≫ colimMap b = 𝟙 _ := by
  have q : (a ≫ b) ≫ r = 𝟙 E ≫ r := by rw [assoc,k,h,id_comp]
  apply colimit.hom_ext
  intro i
  rw [← assoc,ι_colimMap,assoc,ι_colimMap,comp_id]
  have eq := equal_legs e q (colimit.cocone E) i
  rw [NatTrans.comp_app,NatTrans.id_app,id_comp,assoc] at eq
  exact eq

def colim_iso [HasColimit E] [HasColimit G] (e : EventuallyFactors r)
    (g : EventuallyFactors s) {a : E ⟶ G} {b : G ⟶ E} (h : a ≫ s = r) (k : b ≫ r = s) :
    colimit E ≅ colimit G where
  hom := colimMap a
  inv := colimMap b
  hom_inv_id := colim_inverse e h k
  inv_hom_id := colim_inverse g k h

end GLCFoundations.FilteredField.Stage
