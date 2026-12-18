import GLCSpectralGammaClear

/-! # Torsion on the actual cohomology of the signed fiber -/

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

theorem fiber_power {A : Data k V} {B : Data k W} (f : Morph A B)
    (n : ℕ) (y : W) (x : V) :
    ((fiber f).T ^ n) (y,x) = ((B.T ^ n) y,(A.T ^ n) x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',pow_succ',Module.End.mul_apply,ih,
      Module.End.mul_apply,Module.End.mul_apply]
    rfl

variable [Module k[X] V] [IsScalarTower k k[X] V]
  (C : Data k V) (h : ∀ (p : k[X]) x, action C p x = p • x)

/-- Clear the Laurent coordinate first. A second power kills the discrepancy in M. -/
theorem gamma_torsion : PowerTorsion (gamma C h) := by
  rintro j ⟨y,x⟩ hxy dxy
  have e := (fiber_closed (unitMap C h) _ _ dxy).1
  obtain ⟨n,a,ha,ea⟩ := clear C h y ((fiber_grade _ _ _).mp hxy).1
  have eq : (unitMap C h).f (C.δ a + (C.T ^ n) x) = 0 := by
    rw [map_add,(unitMap C h).chain,ea,power_d,power_map,← map_add,e,map_zero]
  obtain ⟨m,hm⟩ := unit_kernel C h _ eq
  rw [map_add] at hm
  refine ⟨m+n,(0,-(C.T ^ m) a),(fiber_grade _ _ _).mpr ⟨Submodule.zero_mem _,?_⟩,?_⟩
  · rw [show j+2*((m+n:ℕ):ℤ)-1 = j-1+2*n+2*m by omega]
    exact Submodule.neg_mem _ (power_degree C _ ha)
  · rw [fiber_d,fiber_power,map_zero,zero_add,map_neg,neg_neg,power_map,ea,map_neg,power_d,
      pow_add,pow_add,Module.End.mul_apply,Module.End.mul_apply,neg_eq_of_add_eq_zero_right hm]

theorem gamma_torsion_H (j : ℤ) (a : H (gamma C h) j) :
    ∃ n : ℕ, powerH (gamma C h) n a = 0 :=
  (torsion_iff _).mp (gamma_torsion C h) j a

end
end GLCSpectral.Koszul.Telescope
