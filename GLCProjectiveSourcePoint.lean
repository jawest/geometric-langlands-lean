import GLCProjectiveSourceCompare
import GLCProjectiveSourceDerived
import GLCProjectiveSourceSpace

/-! Pointwise RΓ on the original signed line and pointwise derived direct image on the underlying abelian sheaves. Both units are computed on chain representatives. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Original
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Augmentation RGamma AlgebraicGeometry TwoChart DerivedCategory
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] bound original_bound
variable (k : Type u) [Field k] (p : ℕ) [NeZero p] [CharP k p]
local notation "Z" => model k
local notation "P" => Global.power k p
local notation "U₀" => Pushed.chart k Side.zero
local notation "U₁" => Pushed.chart k Side.infinity

def directPoint := pushPoint (P).base (homeo k p) (ordinary k p)

def directColimit : IsColimit (directPoint k p) :=
  pushUniversal (P).base (homeo k p) (ordinary k p)

theorem direct_value :
    (directPoint k p).pt = Q.obj (Augmentation.pushed k p) := rfl

theorem direct_unit :
    (directPoint k p).ι.app (CostructuredArrow.mk (𝟙 (Q.obj (original k p)))) =
      Q.map (ordinary k p).hom :=
  push_unit (P).base (homeo k p) (ordinary k p)

def sourcePoint : Cocone (diagram (original k p)) :=
  compute (augment k p) (replacement_good k p)

def sourceColimit : IsColimit (sourcePoint k p) :=
  computeUniversal (augment k p) (replacement_good k p) (augment_quasi k p)

def bridge : (sourcePoint k p).pt ≅ (signedCocone k p).pt :=
  Q.mapIso (signedChain k p)

theorem bridge_unit :
    (sourcePoint k p).ι.app (CostructuredArrow.mk (𝟙 (Q.obj (original k p)))) ≫
        (bridge k p).hom =
      Q.map (sectionsInput k p).hom ≫
        (signedCocone k p).ι.app (CostructuredArrow.mk (𝟙 (Q.obj (Augmentation.pushed k p)))) := by
  rw [signed_unit]
  change (compute (augment k p) (replacement_good k p)).ι.app
    (CostructuredArrow.mk (𝟙 (Q.obj (original k p)))) ≫ Q.map (signedChain k p).hom = _
  rw [compute_unit]
  change Q.map ((gammaLine k).map (augment k p)) ≫ Q.map (signedChain k p).hom = _
  rw [← Q.map_comp, ← Q.map_comp, chain_square]

end
end GLC1.ProjectiveLine.Cartier.Original
