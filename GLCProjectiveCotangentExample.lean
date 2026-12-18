import GLCProjectiveCotangentLaurent
import GLCProjectiveCotangentMaps

/-! Two checks on the actual chart. The relative derivation kills ε, yet ε² dX is visible, and the mixed gauge acts by the induced tensor map. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Cotangent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
variable (k : Type u) [Field k]
local notation "R" => Base k
local notation "A" => (Base k)[X]
local notation "V" => Spec (CommRingCat.of A)
local notation "Z" => space (Base k)
local notation "M₀" => ModuleCat.of A A

abbrev originChart := (chart R Side.zero).opensRange

def fromChart (p : A) : Γ(Z,originChart k) := param Side.zero (originChart k) le_rfl p

theorem d_eps : (signedD k).app (originChart k) (fromChart k (C (eps k))) = 0 :=
  (signedD k).constant Side.zero _ le_rfl (eps k)

theorem quadratic :
    (signedD k).app (originChart k) (fromChart k (C (eps k ^ 2) * X)) =
      fromChart k (C (eps k ^ 2)) • (signedD k).app (originChart k) (fromChart k X) := by
  have z : (signedD k).app (originChart k) (fromChart k (C (eps k ^ 2))) = 0 :=
    (signedD k).constant Side.zero _ le_rfl (eps k ^ 2)
  unfold fromChart at *
  rw [map_mul, (signedD k).mul,z,smul_zero,zero_add]

theorem nonzero :
    (signedD k).app (originChart k) (fromChart k (C (eps k ^ 2) * X)) ≠ 0 := by
  rw [quadratic]
  intro h
  have z : fromChart k (C (eps k ^ 2)) = 0 :=
    (signed_free k Side.zero _ le_rfl).1 (h.trans (zero_smul _ _).symm)
  have e := param_read Side.zero (originChart k) le_rfl (C (eps k ^ 2))
  unfold fromChart at z
  rw [z, map_zero] at e
  have p : poly k ⊤ (C (eps k ^ 2)) = 0 := by
    have he : chart R Side.zero ⁻¹ᵁ originChart k = ⊤ :=
      Scheme.Hom.preimage_opensRange _
    exact (show ∀ U : (V).Opens, poly k U (C (eps k ^ 2)) = 0 → U = ⊤ →
      poly k ⊤ (C (eps k ^ 2)) = 0 from fun _ v r => r ▸ v) _ e.symm he
  have y : C (eps k ^ 2) = (0 : A) := by
    apply GLCAffineCartier.Geometry.numerator_injective M₀
    apply (KUniversal.extract ⊤).injective
    rw [KUniversal.extract_num,KUniversal.extract_num,map_zero]
    exact p
  exact square_ne k (C_injective (y.trans (map_zero _).symm))

theorem rational :
    (signedD ℚ).app (originChart ℚ) (fromChart ℚ (C (eps ℚ))) = 0 ∧
    fromChart ℚ (C (eps ℚ ^ 2)) • (signedD ℚ).app (originChart ℚ) (fromChart ℚ X) ≠ 0 ∧
    rationalForms.hom = tensorMap Cubic.connection Cubic.trivial rationalLine.hom := by
  refine ⟨d_eps ℚ, ?_, ((horizontal_iff _ _ _ _).mp Cubic.rational.2.2.2.1).1⟩
  rw [← quadratic]
  exact nonzero ℚ

end
end GLC1.ProjectiveLine.Cotangent
