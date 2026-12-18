import GLCSpectralTestDivision
import GLCSpectralTestLift

/-! # The exact kernel of localization and recognition of the torsion part -/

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

theorem powerH_at_zero (j : ℤ) (n : ℕ) : powerH C (i := j) n 0 = 0 :=
  map_zero (powerLinear C j n)

theorem periodic_no_torsion (h : Periodic C) (a : H C i) (n : ℕ) (e : powerH C n a = 0) :
    a = 0 :=
  (powers_bijective C h i n).1 (e.trans (powerH_at_zero _ _ _).symm)

/-- A class vanishes on the Laurent open exactly when a power of t kills it.
The exponent depends on the class. -/
theorem eta_kernel (a : H C i) :
    onH (eta C) i a = 0 ↔ ∃ n : ℕ, powerH C n a = 0 := by
  constructor
  · intro e
    obtain ⟨b,rfl⟩ := ((localization_exact C i).2.2 a).mp e
    obtain ⟨n,hn⟩ := support_power C i b
    exact ⟨n,by rw [← power_natural,hn,map_zero]⟩
  · rintro ⟨n,hn⟩
    apply periodic_no_torsion _ (invert_periodic C) _ n
    rw [← power_natural,hn,map_zero]

theorem counit_iff :
    QuasiIso (induced (counit C)) ↔ ∀ j, ∀ a : H C j, ∃ n : ℕ, powerH C n a = 0 := by
  constructor
  · intro h j a
    apply (eta_kernel C a).mp
    apply ((localization_exact C j).2.2 a).mpr
    exact ((qis_onH _ _).mp h j).2 a
  · intro h
    exact supported_qis C ((torsion_iff C).mpr h)

theorem counit_iff_torsion : QuasiIso (induced (counit C)) ↔ PowerTorsion C :=
  (counit_iff C).trans (torsion_iff C).symm

end
end GLCSpectral.Koszul.Telescope
