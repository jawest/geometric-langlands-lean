import GLCApexSplitMaps
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexSplit
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open FieldStages (model)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}
variable {J : Type u} [SmallCategory J] {g : shape J ⟶ ambient k}

open SpaceBridge (plain forward total atStage includeAt step)
open Spaces.Straight (Hom)
open SimplicialModule (underlyingMap)

variable [IsFiltered J] {w : ConeData g 0}
abbrev union (A : Ch k) (g : shape J ⟶ ambient k) := (plain A (strict g)).pt

instance unionKan (A : Ch k) (g : shape J ⟶ ambient k) :
    SSet.KanComplex (union A g) := (SpaceBridge.collected A (strict g)).pt.kan

abbrev port (A : Ch k) (g : shape J ⟶ ambient k) (i : J) :
    (R A).obj (model (Wide.stage g i)) ⟶ union A g := (plain A (strict g)).ι.app i

def apexIso (hw : IsColimitVertex g w) : point (strict g) ≅ model (tip w) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (ordinary hw)

theorem legs (hw : IsColimitVertex g w) (i : J) :
    FilteredField.leg (strict g) i ≫ (apexIso hw).hom = reduced (Wide.inc w i) :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (ordinary hw) i

/-- Comparison from the strict simplicial colimit straight to the
original mapped apex. This uses no preservation result in the Kan nerve. -/
def augment (A : Ch k) (hw : IsColimitVertex g w) : union A g ⟶ (R A).obj (tip w) :=
  (show union A g ⟶ (R A).obj (point (strict g)) from forward A (strict g)) ≫
    (R A).map (apexIso hw).hom ≫ (R A).map (sec (tip w))

theorem on_port (A : Ch k) (hw : IsColimitVertex g w) (i : J) :
    port A g i ≫ augment A hw = (R A).map (reduced (Wide.inc w i)) ≫ (R A).map (sec (tip w)) := by
  have t : port A g i ≫ (show union A g ⟶ (R A).obj (point (strict g)) from forward A (strict g)) =
      (R A).map (FilteredField.leg (strict g) i) := SpaceBridge.square (strict g) i
  rw [augment,← assoc,t,← assoc,← Functor.map_comp,legs]

abbrev enter (A : Ch k) (g : shape J ⟶ ambient k) (i : J) :
    (R A).obj (Wide.stage g i) ⟶ union A g :=
  (R A).map (pr _) ≫ port A g i

theorem commutes (A : Ch k) (hw : IsColimitVertex g w) (i : J) :
    Hom ((R A).map (Wide.inc w i)) (enter A g i ≫ augment A hw) := by
  rw [enter,assoc,on_port]
  exact roundtrip A _

omit [IsFiltered J] in
theorem moves (A : Ch k) (g : shape J ⟶ ambient k) {i j : J} (f : i ⟶ j) :
    Hom ((R A).map (Wide.along g f) ≫ enter A g j) (enter A g i) := by
  have e : (R A).map (reduced (Wide.along g f)) ≫ port A g j = port A g i :=
    (plain A (strict g)).w f
  have r := (outgoing A (Wide.along g f)).post (port A g j)
  rw [assoc,assoc,e] at r
  exact r

end GLCFoundations.ApexSplit
