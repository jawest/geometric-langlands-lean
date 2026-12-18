import GLCProjectiveCFrameGenerator
import GLCProjectiveCFrameVanish

/-! Once the line is trivial, Leibniz and vanishing of global relative forms force horizontality for the induced tensor identification. -/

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
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])
local notation "Z" => space (Base k)

open Cotangent Cohomology
open Effective (forgetMap)
open GLCAffineCartier.Recovery (tensor_second)
local notation "F₀" => glued (form (1 : Bˣ))
local notation "L₀" => glued (line (1 : Bˣ))

variable {S F : (space (Base k)).Modules} (d : underlying S ⟶ underlying F)
    (hd : Connection (signedD k) d)

include hd in
theorem automatic (a : S ≅ L₀) :
    ∃ c : F ≅ F₀, d ≫ forgetMap c.hom = forgetMap a.hom ≫ nabla k (Cubic.trivial («R» := Base k)) := by
  obtain ⟨β,hB,h⟩ := hd
  obtain ⟨C,hC,j⟩ := signed_connection (show NilGauge.Compatible (1 : Bˣ) (0,0) from Cubic.trivial)
  obtain ⟨c,hc⟩ := Infer.tensor_change hB (tensor_second a C hC)
  have small (U : (Z).Opens) (hu : (Cotangent.atlas k).small U) (m : Sec S U) :
      c.hom.val.app (op U) (act d U m) = act (nabla k (Cubic.trivial («R» := Base k))) U (a.hom.val.app (op U) m) := by
    obtain ⟨r,s,rfl⟩ := generated a U hu m
    let i := homOfLE (show U ≤ ⊤ from le_top)
    have ht : c.hom.val.app (op ⊤) (act d ⊤ s) =
        act (nabla k (Cubic.trivial («R» := Base k))) ⊤ (a.hom.val.app (op ⊤) s) :=
      (form_zero _).trans (form_zero _).symm
    have hv := congrArg ((F₀).val.map i.op) ht
    dsimp only at hv
    rw [← PresheafOfModules.naturality_apply, act_res, act_res,
      ← PresheafOfModules.naturality_apply] at hv
    change c.hom.val.app (op U) (act d U (r • S.val.map i.op s)) =
      act (nabla k (Cubic.trivial («R» := Base k))) U (a.hom.val.app (op U) (r • S.val.map i.op s))
    rw [h U, map_add, hc, (c.hom.val.app (op U)).hom.map_smul, hv,
      (a.hom.val.app (op U)).hom.map_smul, j U]
    rfl
  refine ⟨c,?_⟩
  apply (sheafToPresheaf _ _).map_injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro m
  change c.hom.val.app U (act d U.unop m) =
    act (nabla k (Cubic.trivial («R» := Base k))) U.unop (a.hom.val.app U m)
  apply (Cotangent.atlas k).detect (N := F₀) (U := U.unop)
  intro V i hv
  rw [← PresheafOfModules.naturality_apply, act_res, act_res,
    ← PresheafOfModules.naturality_apply]
  exact small V hv _

end
end GLC1.ProjectiveLine.CFrame
