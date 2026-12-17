import GLCStageBasis

/-! # Presentation of an arbitrary field complex after passage to chain homotopy -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "Ch" => SquareTotal.Ch k
local notation "c" => ComplexShape.up ℤ
local notation "M" => Mod k
local notation "q" => HomotopyCategory.quotient M c
local notation "Q" => DerivedCategory.Q (C := M)
local notation "Qh" => DerivedCategory.Qh (C := M)
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)

abbrev index (i : ℤ) : Type u := ↥(Basis.ofVectorSpaceIndex k (X.homology i))
abbrev vectors := Sigma (index X)
def basis (i : ℤ) : Basis (index X i) k (X.homology i) := Basis.ofVectorSpace _ _
abbrev model := zeroDifferentialComplex (fun i => X.homology i)
abbrev stages : Finset (vectors X) ⥤ Ch := pieces k (index X)
abbrev splitCocone : Cocone (stages X) := basisCocone (basis X)

def comparison : Cocone (stages X) :=
  (splitCocone X).extend (fieldCohomologyModelMap X)

theorem comparison_leg (s : Finset (vectors X)) (j : s) :
    leg (term k) s j ≫ (comparison X).ι.app s =
      fieldBasisLeg (basis X) j.val ≫ fieldCohomologyModelMap X :=
  (assoc _ _ _).symm.trans (congrArg (· ≫ fieldCohomologyModelMap X) (generator (basis X) s j))

def strictColimit : IsColimit (splitCocone X) := basisColimit (basis X)

def stageVertex (s : Finset (vectors X)) :
    (PerfectNerve.nerve k).obj (Opposite.op (SimplexCategory.mk 0)) :=
  PerfectNerve.object (perfect k (index X) s)

theorem stage_data : IsFiltered (Finset (vectors X)) ∧
    (∀ s, PerfectNerve.Good ((stages X).obj s)) ∧
    ∀ {s t}, ∀ h : s ⟶ t, Mono ((stages X).map h) :=
  ⟨filtered _,perfect k (index X),fun h => pieces_mono (basis X) h⟩

def quotientColimit : IsColimit ((q).mapCocone (comparison X)) := by
  letI := quotient_sums (k := k) (vectors X)
  letI (s : Finset (vectors X)) := quotient_sums (k := k) ↥s
  refine (mappedColimit q (fieldBasisCofanIsColimit (basis X))).ofIsoColimit
    (Cocones.ext (HomotopyCategory.isoOfHomotopyEquiv (fieldCohomologyModelHomotopyEquiv X)) ?_)
  intro s
  exact ((q).map_comp ((splitCocone X).ι.app s) (fieldCohomologyModelMap X)).symm

def derivedColimit [HasDerivedCategory.{u} (ModuleCat.{u} k)] :
    IsColimit ((Q).mapCocone (comparison X)) := by
  letI : PreservesColimitsOfShape (Discrete (vectors X)) Q := derivedQ_preservesCoproducts
  letI (s : Finset (vectors X)) : PreservesColimitsOfShape (Discrete ↥s) Q :=
    derivedQ_preservesCoproducts
  refine (mappedColimit Q (fieldBasisCofanIsColimit (basis X))).ofIsoColimit
    (Cocones.ext (fieldDerivedCohomologyModelIso X) ?_)
  intro s
  exact ((Q).map_comp ((splitCocone X).ι.app s) (fieldCohomologyModelMap X)).symm

end GLCFoundations.FieldStages
