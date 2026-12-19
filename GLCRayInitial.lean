import GLCRayNerve
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Ray
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
open Straight
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {D E : ℕ ⥤ SSet.{u}}

open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope (naturals inclusion spine_ext generator)
open FieldStages.Weights.Telescope
open FilteredField (Patch EndCap)
variable {L : ℕ ⥤ Kan.{0}} (q : Cocone L)
open ChosenFiniteProducts

theorem track (n : ℕ) :
    Bridge.track (short q) n = toUnit I ≫ eHomEquiv SSet (q.ι.app n) := by
  apply SSet.yonedaEquiv.injective
  have e := Bridge.read_flag (short q) n _ (adjacent q n) (X:=q.pt) rfl rfl rfl
  have w : arrows L n ≫ q.ι.app (n+1) = q.ι.app n := q.w _
  rw [← w]
  exact e

theorem flat (n : ℕ) :
    MonoidalClosed.uncurry (Bridge.track (short q) n) = fst _ ≫ (plain q).ι.app n := by
  rw [track]
  change MonoidalClosed.uncurry (toUnit I ≫ MonoidalClosed.curry' ((plain q).ι.app n)) = _
  rw [MonoidalClosed.uncurry_natural_left,MonoidalClosed.curry',MonoidalClosed.uncurry_curry]
  rfl

theorem readings (Y : Kan.{0}) :
    Bridge.image (short q) Y = includeMap (plain q) Y.val := by
  apply family_ext
  intro n
  rw [Bridge.image,watch_pack,Bridge.vary,flat]
  change vary (𝟙 (maps (plain q).pt Y.val)) (fst _ ≫ (plain q).ι.app n) = _
  rw [vary_constant,id_comp]
  exact (show watch (includeMap (plain q) Y.val) n =
    fst _ ≫ Spaces.restrict ((plain q).ι.app n) Y.val from by
      rw [includeMap,watch_pack];rfl).symm

theorem universal (e : ∀ Y : Kan.{0}, EquivMap (includeMap (plain q) Y.val)) :
    IsColimitVertex (seq L) (full q) := by
  letI := Spaces.quasicategory.{0}
  refine (FieldStages.Weights.Telescope.Ordinal.initial_iff (front L) _).mpr
    (Bridge.initiality (b:=short q) ?_)
  intro Y
  rw [readings]
  exact e Y

end GLCFoundations.Spaces.Ray
