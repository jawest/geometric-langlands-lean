import Mathlib.CategoryTheory.Limits.IsLimit

/-! A cocone comparison when each transition eventually factors through its observation.
No filtering assumption or naturality of the chosen pointwise sections is needed. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w w'
namespace GLCFoundations.FilteredField.Stage
variable {J : Type u} [Category.{v} J] {C : Type w} [Category.{w'} C]
  {E F : J ⥤ C} (r : E ⟶ F)

def through (c : Cocone F) : Cocone E := ⟨c.pt,r ≫ c.ι⟩

def EventuallyFactors : Prop :=
  ∀ i : J, ∃ j, ∃ a : i ⟶ j, ∃ h : F.obj i ⟶ E.obj j, E.map a = r.app i ≫ h

variable (s : ∀ i, F.obj i ⟶ E.obj i) (hs : ∀ i, s i ≫ r.app i = 𝟙 _)
  (e : EventuallyFactors r)

include hs e in
theorem leg (d : Cocone E) (i : J) : r.app i ≫ s i ≫ d.ι.app i = d.ι.app i := by
  obtain ⟨j,a,h,b⟩ := e i
  rw [← d.w a,b,assoc (r.app i) h,← assoc (s i),hs,id_comp]

def descend (hs : ∀ i, s i ≫ r.app i = 𝟙 _) (e : EventuallyFactors r)
    (d : Cocone E) : Cocone F where
  pt := d.pt
  ι :=
    { app := fun i => s i ≫ d.ι.app i
      naturality := by
        intro i j a
        change F.map a ≫ s j ≫ d.ι.app j = (s i ≫ d.ι.app i) ≫ 𝟙 _
        rw [comp_id,← id_comp (F.map a),← hs i,assoc (s i),← r.naturality a,assoc,assoc,
          leg r s hs e d j,d.w] }

def transfer (hs : ∀ i, s i ≫ r.app i = 𝟙 _) (e : EventuallyFactors r)
    {c : Cocone F} (hc : IsColimit c) : IsColimit (through r c) where
  desc d := hc.desc (descend r s hs e d)
  fac d i := by
    change (r.app i ≫ c.ι.app i) ≫ _ = _
    rw [assoc,hc.fac]
    exact leg r s hs e d i
  uniq d m h := by
    apply hc.uniq (descend r s hs e d)
    intro i
    change c.ι.app i ≫ m = s i ≫ d.ι.app i
    rw [← h i]
    change _ = s i ≫ (r.app i ≫ c.ι.app i) ≫ m
    rw [← assoc (s i),← assoc (s i),hs,id_comp]

end GLCFoundations.FilteredField.Stage
