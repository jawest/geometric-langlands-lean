import GLCProjectiveDualBase

/-! Factor the restriction of a relative derivation to affine numerators through Mathlib's Kähler module, with the module structure induced by the numerator map. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.KUniversal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective

open KaehlerDifferential
variable {R A S N : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing S]
    [AddCommGroup N] [Module S N] (φ : A →+* S) (δ : S →+ N)
    (mul : ∀ a b, δ (a*b) = b • δ a + a • δ b)
    (hc : ∀ c : R, δ (φ (algebraMap R A c)) = 0)
include mul hc

theorem lift_numerators :
    letI := Module.compHom N φ
    ∃ l : Ω[A⁄R] →ₗ[A] N, ∀ a, l (D R A a) = δ (φ a) := by
  letI := Module.compHom N φ
  letI := Module.compHom N (φ.comp (algebraMap R A))
  letI : IsScalarTower R A N := ⟨fun c a x => by
    change φ (c • a) • x = φ (algebraMap R A c) • (φ a • x)
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let d : Derivation R A N := {
    toFun := fun a => δ (φ a)
    map_add' := fun a b => by rw [map_add, map_add]
    map_smul' := fun c a => by
      change δ (φ (c • a)) = φ (algebraMap R A c) • δ (φ a)
      rw [Algebra.smul_def, map_mul, mul, hc, smul_zero, zero_add]
    map_one_eq_zero' := by change δ (φ 1) = 0; simpa only [map_one] using hc 1
    leibniz' := fun a b => by
      change δ (φ (a*b)) = φ a • δ (φ b) + φ b • δ (φ a)
      rw [map_mul, mul, add_comm] }
  exact ⟨d.liftKaehlerDifferential, fun a => d.liftKaehlerDifferential_comp_D a⟩

theorem derivative_formula (e : Ω[A⁄R] ≃ₗ[A] A) (r : A) (hr : e (D R A r) = 1)
    (a : A) : δ (φ a) = φ (e (D R A a)) • δ (φ r) := by
  letI := Module.compHom N φ
  obtain ⟨l,h⟩ := lift_numerators φ δ mul hc
  have he : D R A a = e (D R A a) • D R A r := by
    apply e.injective
    rw [map_smul, hr, smul_eq_mul, mul_one]
  rw [← h a, congrArg l he, map_smul, h]
  rfl

end
end GLC1.ProjectiveLine.KUniversal
