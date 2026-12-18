import GLCProjectiveAFrameGlobal

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Infer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

open GLCAffineTildeHomUnique
open KUniversal (extract extract_num)
section
variable {R B : Type u} [CommRing R] [CommRing B] (φ : R →+* B)
local notation "F" => Spec.map (CommRingCat.ofHom φ)
local notation "𝓊" A => Iso.hom (GLCAffineTildeUnit.sheafIso (R := A))

theorem unweighted :
    edge φ 1 ≫ (push F).map (𝓊 B) = (𝓊 R) ≫ toPushUnit F := by
  apply hom_ext_of_numerator
  intro a
  change extract ⊤ ((edge φ 1).val.app (op ⊤) (numerator (ModuleCat.of R R) ⊤ a)) =
    (toPushUnit F).val.app (op ⊤) (extract ⊤ (numerator (ModuleCat.of R R) ⊤ a))
  rw [edge_num, extract_num, extract_num, toPushUnit_app, pull_const]
  simp

theorem detect (a : R)
    (h : scale a ≫ (𝓊 R) ≫ toPushUnit F = (𝓊 R) ≫ toPushUnit F) : φ a = 1 := by
  have e := congrArg (fun g : tilde (ModuleCat.of R R) ⟶ target φ =>
    g.val.app (op ⊤) (numerator (ModuleCat.of R R) ⊤ 1)) h
  change (toPushUnit F).val.app (op ⊤) (extract ⊤ ((scale a).val.app (op ⊤)
    (numerator (ModuleCat.of R R) ⊤ 1))) = (toPushUnit F).val.app (op ⊤)
    (extract ⊤ (numerator (ModuleCat.of R R) ⊤ 1)) at e
  rw [scale_num, mul_one, extract_num, extract_num, toPushUnit_app, toPushUnit_app,
    pull_const, pull_const, map_one φ] at e
  exact (AFrame.poly_bij B).1 e

end
end
end GLC1.ProjectiveLine.Infer
