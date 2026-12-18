import GLCSpectralTestPowers

/-! # Division by t in homogeneous degrees on the Laurent tensor -/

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

/-- A sufficient chain-level condition, with injectivity on the ambient
space and a degree-prescribed preimage for every homogeneous vector. -/
theorem periodic_of_strict (hi : Function.Injective C.T)
    (hs : ∀ j, ∀ y ∈ C.gr (j+2), ∃ x ∈ C.gr j, C.T x = y) : Periodic C := by
  intro j
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a e
    obtain ⟨z,rfl⟩ := cls_surjective _ j a
    change powerH C 1 (cls C z) = 0 at e
    rw [powerH_zero,pow_one] at e
    obtain ⟨y,hy,dy⟩ := e
    rw [show j+2*((1:ℕ):ℤ)-1 = j-1+2 by omega] at hy
    obtain ⟨x,hx,rfl⟩ := hs (j-1) y hy
    exact (cls_zero C z).mpr ⟨x,hx,hi ((C.commute x).symm.trans dy)⟩
  · intro a
    obtain ⟨z,rfl⟩ := cls_surjective _ (j+2) a
    obtain ⟨x,hx,e⟩ := hs j _ (read_degree _ z)
    have dx : C.δ x = 0 := hi (by rw [← C.commute,e,read_closed,map_zero])
    obtain ⟨w,rfl⟩ := realize _ hx dx
    refine ⟨cls _ w,?_⟩
    change powerH C 1 (cls C w) = _
    rw [powerH_cls]
    apply congrArg (cls C)
    apply read_injective
    rw [read_power,pow_one,e]

theorem invert_periodic : Periodic (invert C) := by
  letI := ambient C
  letI := tower C
  let h : ∀ (p : k[X]) x, action C p x = p • x := fun _ _ => rfl
  change Periodic (localized C h)
  apply periodic_of_strict
  · simpa only [pow_one] using local_injective C h 1
  · intro j y hy
    obtain ⟨n,a,ha,e⟩ := clear C h y hy
    rw [show j+2+2*n = j+2*((n+1:ℕ):ℤ) by omega] at ha
    refine ⟨_,pole_degree C h (n+1) ha,?_⟩
    apply local_injective C h n
    rw [← Module.End.mul_apply,← pow_succ,cancel_pole,e]

end
end GLCSpectral.Koszul.Telescope
