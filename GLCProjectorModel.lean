import GLCTransferTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y : Ch k} {f : X ⟶ X}

/-- Transport across the chosen deformation retract of X onto cohomology. -/
def onModel (f : X ⟶ X) : model X ⟶ model X :=
  fieldCohomologyModelMap X ≫ f ≫ fieldCohomologyModelProjection X

theorem component (f : X ⟶ X) (i : ℤ) :
    (onModel f).f i = homologyMap f i := by
  change (fieldCohomologySection X i ≫ X.iCycles i) ≫ f.f i ≫
    fieldCyclesRetraction X i ≫ X.homologyπ i = _
  rw [assoc,← assoc (X.iCycles i),← cyclesMap_i,assoc (cyclesMap f i),
    fieldCyclesRetraction_comp_assoc,← homologyπ_naturality,← assoc,
    fieldCohomologySection_π,id_comp]

theorem independent {g : X ⟶ X} (a : Homotopy f g) : onModel f = onModel g := by
  apply HomologicalComplex.Hom.ext
  funext i
  rw [component,component,a.homologyMap_eq]

theorem degree_square (a : Homotopy (f ≫ f) f) (i : ℤ) :
    (onModel f).f i ≫ (onModel f).f i = (onModel f).f i := by
  rw [component,← homologyMap_comp,a.homologyMap_eq]

theorem strict_square (a : Homotopy (f ≫ f) f) : onModel f ≫ onModel f = onModel f := by
  apply HomologicalComplex.Hom.ext
  exact funext (degree_square a)

/-- The strict image of the projection on the split complex. -/
abbrev piece (f : X ⟶ X) := Limits.image (onModel f)

abbrev onto (f : X ⟶ X) : X ⟶ piece f :=
  fieldCohomologyModelProjection X ≫ factorThruImage (onModel f)

abbrev backTo (f : X ⟶ X) : piece f ⟶ X :=
  Limits.image.ι (onModel f) ≫ fieldCohomologyModelMap X

theorem section_eq (a : Homotopy (f ≫ f) f) : backTo f ≫ onto f = 𝟙 _ := by
  unfold backTo onto
  rw [assoc,← assoc (fieldCohomologyModelMap X),fieldCohomologyModelMap_projection,id_comp]
  exact (canonical _ (strict_square a)).section_eq

/-- This composite agrees with f up to an explicit chain homotopy,
without any idempotence hypothesis. -/
def round (f : X ⟶ X) : Homotopy (onto f ≫ backTo f) f := by
  let t := (fieldCohomologyModelHomotopy X).symm
  unfold onto backTo
  rw [assoc,← assoc (factorThruImage _),Limits.image.fac,onModel]
  simpa only [assoc,id_comp,comp_id] using ((t.compRight f).comp t)

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
