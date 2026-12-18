import GLCSpectralGammaTorsion
import GLCSpectralGammaVanish

/-! # The canonical action on any strict complex and idempotence via projection -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

variable (C : Data k V)

/-- Restrict scalars along the polynomial action, even when the ambient space
has no distinguished external polynomial-module instance. -/
def ambient : Module k[X] V := Module.compHom V (action C).toRingHom

theorem tower : letI := ambient C; IsScalarTower k k[X] V := by
  letI := ambient C
  refine IsScalarTower.of_algebraMap_smul (fun a x => ?_)
  change action C (algebraMap k k[X] a) x = a • x
  rw [AlgHom.commutes]
  rfl

abbrev invert :=
  @localized k _ V _ _ (ambient C) (tower C) C (fun _ _ => rfl)

def eta : Morph C (invert C) :=
  @unitMap k _ V _ _ (ambient C) (tower C) C (fun _ _ => rfl)

/-- Γ(C) is Cone(C → L ⊗ C)[−1] with the scalar action supplied by C itself. -/
abbrev supportFiber := fiber (eta C)

def counit := forgetFiber (eta C)

theorem canonical_torsion : PowerTorsion (supportFiber C) :=
  @gamma_torsion k _ V _ _ (ambient C) (tower C) C (fun _ _ => rfl)

theorem canonical_vanish (ht : PowerTorsion C) : Boundaries (invert C) :=
  @torsion_local k _ V _ _ (ambient C) (tower C) C (fun _ _ => rfl) ht

theorem supported_qis (ht : PowerTorsion C) : QuasiIso (induced (counit C)) :=
  forget_qis (eta C) (canonical_vanish C ht)

theorem idempotence : QuasiIso (induced (counit (supportFiber C))) :=
  supported_qis _ (canonical_torsion C)

theorem localized_fiber_acyclic : Boundaries (invert (supportFiber C)) :=
  canonical_vanish _ (canonical_torsion C)

theorem localized_fiber_H (j : ℤ) (a : H (invert (supportFiber C)) j) : a = 0 := by
  obtain ⟨z,rfl⟩ := cls_surjective _ j a
  exact (cls_zero _ _).mpr (localized_fiber_acyclic C _ _ (read_degree _ z) (read_closed _ z))

end
end GLCSpectral.Koszul.Telescope
