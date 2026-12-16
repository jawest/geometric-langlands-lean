import GLCAffineCartierKernel
import Mathlib.RingTheory.Localization.Module

/-!
# Laurent linearity and naturality of the horizontal restriction comparison
-/

open CategoryTheory Polynomial GLCAffineOperator
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "Sₓ" => Submonoid.powers (X : k[X])
local notation "H" => CategoryTheory.Equivalence.inverse (equivalence k p)
local notation "B" => AwayX k

section
variable (P : Differential k p)

/-- Downstairs Laurent scalars act on the horizontal kernel by localization. -/
def kernelScalars : Module B ((H).obj (onPuncture P).obj) := by
  let idK : Module.End k[X] ((H).obj (onPuncture P).obj) := LinearMap.id
  letI : IsLocalizedModule Sₓ idK := (local_iff k p _).mpr (onPuncture P).property
  exact IsLocalizedModule.module Sₓ idK

attribute [local instance] kernelScalars

def chartKernelLaurent :
    LocalizedModule Sₓ ((H).obj P) ≃ₗ[B] ((H).obj (onPuncture P).obj) := by
  let idK : Module.End k[X] ((H).obj (onPuncture P).obj) := LinearMap.id
  letI : IsLocalizedModule Sₓ idK := (local_iff k p _).mpr (onPuncture P).property
  letI : IsScalarTower k[X] B ((H).obj (onPuncture P).obj) :=
    IsLocalizedModule.isScalarTower_module Sₓ idK
  exact (chartKernelEquiv P).extendScalarsOfIsLocalization Sₓ B

/-- Including in the upstairs localization makes the scalar map explicit. -/
theorem chartKernel_scalar (b : B) (x : LocalizedModule Sₓ ((H).obj P)) :
    underlying (onPuncture P).obj (chartKernelLaurent P (b • x)) =
      act (onPuncture P).property (substitute k p b)
        (underlying (onPuncture P).obj (chartKernelLaurent P x)) := by
  rw [map_smul]
  exact inclusion_scalar (onPuncture P) b (chartKernelLaurent P x)

theorem chartKernel_map (x : (H).obj P) :
    chartKernelLaurent P (LocalizedModule.mkLinearMap Sₓ _ x) = kernelMap (chartMap P) x := by
  letI := chartMap_localization P
  exact kernelEquiv_map (chartMap P) x

end

variable {P Q : Differential k p} (g : HorizontalHom P Q)

/-- Localize a horizontal map, checking the operator square on all fractions. -/
def punctureMap : HorizontalHom (onPuncture P).obj (onPuncture Q).obj := by
  letI := chartMap_localization P
  letI := chartMap_localization Q
  let l := IsLocalizedModule.map Sₓ (chartMap P).hom (chartMap Q).hom g.hom
  have h (x : P.carrier) : l ((chartMap P).hom x) = (chartMap Q).hom (g.hom x) :=
    IsLocalizedModule.map_apply _ _ _ _ _
  refine ⟨l, ?_⟩
  intro y
  obtain ⟨n, x, e⟩ := clear_power p (chartMap P).hom y
  apply cancel_power p (chartMap Q).hom n
  rw [← map_smul, ← connection_power, ← connection_power, ← map_smul, e,
    ← (chartMap P).comm x, h, h, g.comm x, (chartMap Q).comm]

theorem punctureMap_numerator (x : P.carrier) :
    (punctureMap g).hom ((chartMap P).hom x) = (chartMap Q).hom (g.hom x) := by
  letI := chartMap_localization P
  letI := chartMap_localization Q
  exact IsLocalizedModule.map_apply Sₓ (chartMap P).hom (chartMap Q).hom g.hom x

/-- The comparison is natural for horizontal morphisms between chart modules. -/
theorem chartKernel_natural :
    (kernelMap (punctureMap g)).comp (chartKernelEquiv P).toLinearMap =
      (chartKernelEquiv Q).toLinearMap.comp
        (IsLocalizedModule.map Sₓ (LocalizedModule.mkLinearMap Sₓ ((H).obj P))
          (LocalizedModule.mkLinearMap Sₓ ((H).obj Q)) (kernelMap g)) := by
  letI := chartMap_localization P
  letI := chartMap_localization Q
  letI := kernel_localization (chartMap Q)
  apply IsLocalizedModule.ext Sₓ (LocalizedModule.mkLinearMap Sₓ ((H).obj P))
    (IsLocalizedModule.map_units (kernelMap (chartMap Q)))
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, IsLocalizedModule.map_apply,
    chartKernelEquiv, kernelEquiv_map]
  exact underlying_injective _ (punctureMap_numerator g (underlying P x))

end
end GLCAffineCartier.Punctured
