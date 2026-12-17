import GLCProjectiveZeroSigned

/-! Pointwise right-derived global sections for the ordinary signed complex, with comparison at the identity of the localization. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.RegularDR
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open AlgebraicGeometry TwoChart Cartier Cartier.Direct Cartier.Augmentation Cohomology
variable (k : Type u) [Field k]
local notation "Z" => model k
local notation "U₀" => Pushed.chart k Side.zero
local notation "U₁" => Pushed.chart k Side.infinity
local notation "O₀" => downstairs k 1
local notation "Ω₁" => downstairs k Polynomial.X
local notation "F" => underlying (Data.glued O₀)
local notation "G" => underlying (Data.glued Ω₁)
local notation "r₀" => rows U₀ U₁ (differential k)
local notation "T" => total r₀
local notation "f₀" => Pushed.functionLine k
local notation "ω₁" => FormSum.signedLine k
local notation "S" => ShortComplex.map (DeRham.total k) (forgetK k)
open DerivedCategory
open Cartier.RGamma (gamma value diagram compute computeUniversal compute_unit sectionComparison injectives)
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cohomology.enough
attribute [local instance] bound

/-- A concrete comparison with the bounded-below injective model. -/
def injectiveComparison :
    Q.obj (window ((DeRham.total k).map (forgetK k))) ≅
      Q.obj ((gamma (Z).carrier).obj (injectives (replacement k))) :=
  (Q.mapIso (signedChain k)).symm ≪≫ sectionComparison (replacement k) (replacement_good k)

def evaluatedCocone : Cocone (diagram (original k)) :=
  compute (augment k) (replacement_good k)

def evaluatedColimit : IsColimit (evaluatedCocone k) :=
  computeUniversal (augment k) (replacement_good k) (augment_quasi k)

/-- Use the already checked chain isomorphism after taking Γ. -/
def signedCocone : Cocone (diagram (original k)) :=
  (evaluatedCocone k).extend (Q.map (signedChain k).hom)

theorem signed_value :
    (signedCocone k).pt = Q.obj (window ((DeRham.total k).map (forgetK k))) := rfl

def signedColimit : IsColimit (signedCocone k) :=
  let e : (evaluatedCocone k).pt ≅ Q.obj (window ((DeRham.total k).map (forgetK k))) :=
    Q.mapIso (signedChain k)
  IsColimit.extendIso e.hom (evaluatedColimit k)

theorem signed_unit :
    (signedCocone k).ι.app (CostructuredArrow.mk (𝟙 (Q.obj (original k)))) =
      Q.map ((gamma (Z).carrier).map (augment k) ≫ (signedChain k).hom) := by
  rw [Q.map_comp]
  exact compute_unit (augment k) (replacement_good k) =≫ Q.map (signedChain k).hom

theorem hasRGamma :
    CategoryTheory.Functor.HasPointwiseLeftKanExtensionAt Q
      (value (Z).carrier) (Q.obj (original k)) :=
  ⟨⟨⟨_, signedColimit k⟩⟩⟩

/-- The signed model is canonically isomorphic to every other pointwise value. -/
def canonical {s : Cocone (diagram (original k))} (h : IsColimit s) :
    Q.obj (window ((DeRham.total k).map (forgetK k))) ≅ s.pt :=
  (signedColimit k).coconePointUniqueUpToIso h

theorem canonical_unit {s : Cocone (diagram (original k))} (h : IsColimit s) :
    Q.map ((gamma (Z).carrier).map (augment k) ≫ (signedChain k).hom) ≫
      (canonical k h).hom = s.ι.app (CostructuredArrow.mk (𝟙 (Q.obj (original k)))) := by
  rw [← signed_unit]
  exact (signedColimit k).comp_coconePointUniqueUpToIso_hom h _

end
end GLC1.ProjectiveLine.RegularDR
