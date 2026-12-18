import GLCProjectiveCFrameTransition
import GLCProjectiveInferGenerator

/-! The global unit section generates on all subopens of either chart. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "B" => LaurentPolynomial (Base k)
local notation "Z" => space (Base k)

open Cotangent (ringChart atlas unitSection unit_read unit_res)
open KUniversal (extract extract_one)
open Effective (pr)
local notation "r" => boundary (line (1 : Bˣ))
local notation "L₀" => glued (line (1 : Bˣ))

theorem spans (U : (Z).Opens) (hu : (Cotangent.atlas k).small U)
    (m : Sec (L₀) U) :
    ∃ a : Γ(Z,U), m = a • unitSection k U := by
  obtain ⟨i,hi⟩ := hu
  let V := chart (Base k) i ⁻¹ᵁ U
  let e := ringChart i U hi
  let a := e.symm (extract V ((pr r i).val.app (op U) m))
  refine ⟨a,?_⟩
  apply (Effective.bij (chart (Base k)) (opening (Base k)) (common (Base k)) (route (Base k)) (Cubic.square (Base k))
    (toCommon (line (1 : Bˣ))) i U hi).1
  have h : (pr r i).val.app (op U) (a • unitSection k U) =
      e a • (show Sec (chartLine k) V from (pr r i).val.app (op U) (unitSection k U)) :=
    ((pr r i).val.app (op U)).hom.map_smul a _
  rw [unit_read] at h
  refine Eq.trans ?_ h.symm
  apply (extract V).injective
  exact Eq.trans (e.apply_symm_apply _).symm (extract_one V (e a)).symm

variable {S : (space (Base k)).Modules}

theorem generated (e : S ≅ L₀) (U : (Z).Opens) (hu : (Cotangent.atlas k).small U)
    (m : Sec S U) : ∃ (a : Γ(Z,U)) (s : Sec S ⊤),
      m = a • S.val.map (homOfLE (show U ≤ ⊤ from le_top)).op s := by
  obtain ⟨a,ha⟩ := spans U hu (e.hom.val.app (op U) m)
  refine ⟨a, e.inv.val.app (op ⊤) (unitSection k ⊤), ?_⟩
  rw [← PresheafOfModules.naturality_apply, unit_res]
  have H := iso_cancel e U m
  rw [ha] at H
  exact H.symm.trans ((e.inv.val.app (op U)).hom.map_smul a _)

end
end GLC1.ProjectiveLine.CFrame
