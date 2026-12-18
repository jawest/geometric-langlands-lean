import GLCProjectiveNilFramesUnits

/-! The reduction equation on coefficients gives the actual square of pulled-back maps of free module sheaves on each affine chart. -/

open CategoryTheory AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.NilFrames
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial NilGauge
variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

open TwoChart
open Cubic (Weights glued readIso read_eq)
local notation "π" => Spec.map (CommRingCat.ofHom φ)

theorem scale (a : R) :
    (pull π).map (Effective.scale a) ≫ (Effective.edgeIso φ 1).hom =
      (Effective.edgeIso φ 1).hom ≫ Effective.scale (φ a) := by
  apply ((schemeAdj π).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right]
  exact Effective.scale_square φ 1 1 a (φ a) (by rw [Units.val_one,one_mul,mul_one])

variable {s t : Weights R} {x y : Weights S}
local notation "ι" => Spec.map (CommRingCat.ofHom (mapRingHom φ))
local notation "E" => Effective.edgeIso (mapRingHom φ) 1

def Restricts (g : glued s ≅ glued t) (f : glued x ≅ glued y) : Prop :=
  ∀ i : Side.{u}, (pull ι).map (readIso g i).hom ≫ (E).hom =
    (E).hom ≫ (readIso f i).hom

theorem restricts_of_read (g : glued s ≅ glued t) (f : glued x ≅ glued y)
    (h : ∀ i, chart φ (Cubic.read g i) = Cubic.read f i) : Restricts φ g f := by
  intro i
  rw [read_eq,read_eq,← h i]
  exact scale (mapRingHom φ) (Cubic.read g i).val

end
end GLC1.ProjectiveLine.NilFrames
