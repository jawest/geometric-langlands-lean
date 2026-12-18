import GLCSpectralGammaClear

/-! # Localization kills complexes with elementwise power-torsion cohomology -/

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

open TensorProduct
variable [Module k[X] V] [IsScalarTower k k[X] V]
  (C : Data k V) (h : ∀ (p : k[X]) x, action C p x = p • x)

theorem torsion_local (ht : PowerTorsion C) : Boundaries (localized C h) := by
  intro j y hy dy
  obtain ⟨n,a,ha,ea⟩ := clear C h y hy
  obtain ⟨m,hm⟩ := unit_kernel C h (C.δ a) (by
    rw [(unitMap C h).chain,ea,power_d,dy,map_zero])
  obtain ⟨r,b,hb,db⟩ := ht _ _ (power_degree C m ha) (by rw [power_d,hm])
  let N := r + (m+n)
  refine ⟨(T (-(N:ℤ)) : LP k) ⊗ₜ[k[X]] b,pole_degree C h N ?_,?_⟩
  · rw [show j-1 + 2*(N:ℤ) = j+2*n+2*m+2*r-1 by dsimp [N]; omega]
    exact hb
  · apply local_injective C h N
    rw [← power_d,cancel_pole,← (unitMap C h).chain,db,power_map,power_map,ea]
    dsimp [N]
    rw [pow_add,pow_add,Module.End.mul_apply,Module.End.mul_apply]

theorem local_H_zero (ht : PowerTorsion C) (j : ℤ) (a : H (localized C h) j) : a = 0 := by
  obtain ⟨z,rfl⟩ := cls_surjective _ j a
  exact (cls_zero _ _).mpr (torsion_local C h ht _ _ (read_degree _ z) (read_closed _ z))

theorem gamma_of_torsion (ht : PowerTorsion C) :
    QuasiIso (induced (forgetFiber (unitMap C h))) :=
  forget_qis _ (torsion_local C h ht)

end
end GLCSpectral.Koszul.Telescope
