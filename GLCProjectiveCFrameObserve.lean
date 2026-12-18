import GLCProjectiveCFrameRoutes

/-! Detect agreement after reduction by transposing along the common open. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 155000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "A" => (Base k)[X]
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])

open Infer (post triple)
open Effective (edgeIso)
local notation "𝓊" P => Iso.hom (GLCAffineTildeUnit.sheafIso («R» := P))
section
variable {P Q D : Type u} [CommRing P] [CommRing Q] [CommRing D]
    {Y : Scheme.{u}} {N : Y.Modules}
local notation:max "Sp" U:max => Spec (CommRingCat.of U)
local notation "aff" ψ => Spec.map (CommRingCat.ofHom ψ)
local notation:max "free" U:max => tilde (ModuleCat.of U U)

def observe (ψ : Q →+* D) (w : Sp Q ⟶ Y)
    (a : (pull w).obj N ≅ free Q) :=
  (schemeAdj w).homEquiv _ _ (a.hom ≫ (𝓊 Q) ≫ toPushUnit (aff ψ))

theorem formula (φ : P →+* Q) (ψ : Q →+* D)
    (π : Sp P ⟶ Y) (w : Sp Q ⟶ Y) (h : (aff φ) ≫ π = w)
    (a : (pull π).obj N ≅ free P) (t : Qˣ) (ht : t = 1) :
    observe ψ w (Charts.onOverlap π _ w h a ≪≫ edgeIso φ t) =
    post π ((aff ψ) ≫ (aff φ)) ((aff ψ) ≫ w) (by rw [Category.assoc,h])
      ((schemeAdj π).homEquiv _ _ a.hom)
      ((𝓊 P) ≫ toPushUnit ((aff ψ) ≫ (aff φ))) := by
  have e := edge_unit φ π w h a t ht
  refine (append_unit w (aff ψ) ((Charts.onOverlap π _ w h a).hom ≫ (edgeIso φ t).hom) (𝓊 Q) e).trans ?_
  exact triple π (aff φ) w h (aff ψ) _ _ rfl rfl
    ((schemeAdj π).homEquiv _ _ a.hom) (𝓊 P)

theorem read_one (ψ : Q →+* D) (w : Sp Q ⟶ Y)
    (a b : (pull w).obj N ≅ free Q) (x : Q)
    (h : a.hom ≫ Effective.scale x = b.hom)
    (e : observe ψ w b = observe ψ w a) : ψ x = 1 := by
  apply Infer.detect ψ x
  apply (cancel_epi a.hom).mp
  rw [← Category.assoc,h]
  exact ((schemeAdj w).homEquiv _ _).injective e
end

end
end GLC1.ProjectiveLine.CFrame
