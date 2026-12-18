import GLCSpectralTestKernel

/-! # Detection of the local part and the intersection of both tests -/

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

theorem eta_iff_periodic : QuasiIso (induced (eta C)) ↔ Periodic C := by
  constructor
  · intro h
    exact period_reflect _ (eta C) h (invert_periodic C)
  · intro h
    apply (qis_onH _ _).mpr
    intro j
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro a e
      obtain ⟨n,hn⟩ := (eta_kernel C a).mp e
      exact periodic_no_torsion C h a n hn
    · intro y
      obtain ⟨n,b,hb⟩ := eta_clear C y
      obtain ⟨a,rfl⟩ := (powers_bijective C h j n).2 b
      refine ⟨a,(powers_bijective _ (invert_periodic C) j n).1 ?_⟩
      rwa [← power_natural]

theorem eta_iff : QuasiIso (induced (eta C)) ↔
    ∀ j, IsIso (ModuleCat.ofHom (periodH C j)) :=
  (eta_iff_periodic C).trans (periodic_iff_iso C)

theorem intersection_iff :
    QuasiIso (induced (counit C)) ∧ QuasiIso (induced (eta C)) ↔
    ∀ j, ∀ a : H C j, a = 0 := by
  rw [counit_iff,eta_iff_periodic]
  constructor
  · rintro ⟨ht,hp⟩ j a
    obtain ⟨n,hn⟩ := ht j a
    exact periodic_no_torsion C hp a n hn
  · intro h
    refine ⟨fun j a => ⟨0,h _ _⟩,fun j => ⟨?_,?_⟩⟩
    · intro a b _
      exact (h j a).trans (h j b).symm
    · intro y
      exact ⟨0,(map_zero _).trans (h _ y).symm⟩

end
end GLCSpectral.Koszul.Telescope
