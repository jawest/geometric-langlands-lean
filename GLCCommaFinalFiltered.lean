import Mathlib.CategoryTheory.Filtered.Final
import GLCCommaFinalBridge
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.CommaFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly FilteredField
open CoherentNerve.Span (reverse clock turn)
open EndpointPath (I hold)
open PathExtension (endpoint)
open DirectFinal (Good contracted)
open Windows (Bounds part)
variable {J C D : Type u} [SmallCategory J] [SmallCategory C] [SmallCategory D]
  {S E : SSet.{u+1}} {t : SimplexCategoryᵒᵖ} {n m : ℕ}

open Bridge
variable (F : C ⥤ D) [IsFiltered C] [F.Final]

theorem reach (x : Bridge F) : ∃ i : C, Nonempty (x ⟶ high i) := by
  cases x with
  | high c => exact ⟨c,⟨𝟙 _⟩⟩
  | low d => exact ((CategoryTheory.Functor.final_iff_of_isFiltered F).mp inferInstance).1 d

/-- The only mixed equalization uses the actual comma condition. -/
theorem equal {x : Bridge F} (c : C) (f g : x ⟶ high c) :
    ∃ i : C, ∃ a : c ⟶ i, f ≫ (upper F).map a = g ≫ (upper F).map a := by
  cases x with
  | high b => exact IsFilteredOrEmpty.cocone_maps (C:=C) (X:=b) (Y:=c) f g
  | low d => exact CategoryTheory.Functor.Final.exists_coeq F (d:=d) (c:=c) f g

instance filtered : IsFiltered (Bridge F) where
  nonempty := ⟨high (IsFiltered.nonempty (C:=C)).some⟩
  cocone_objs x y := by
    obtain ⟨i,⟨a⟩⟩ := reach F x
    obtain ⟨j,⟨b⟩⟩ := reach F y
    obtain ⟨z,r,s,_⟩ := IsFilteredOrEmpty.cocone_objs i j
    exact ⟨high z,a ≫ (upper F).map r,b ≫ (upper F).map s,trivial⟩
  cocone_maps := by
    intro x y f g
    obtain ⟨i,⟨a⟩⟩ := reach F y
    obtain ⟨j,b,h⟩ := equal F i (f ≫ a) (g ≫ a)
    exact ⟨high j,a ≫ (upper F).map b,by rwa [← assoc,← assoc]⟩

end GLCFoundations.CommaFinal
