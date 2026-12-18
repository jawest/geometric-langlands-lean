import GLCSpectralGammaFunctor

/-! # Classes with exact annihilation exponent in the direct localization fiber -/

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

theorem local_zero_d (hd : ∀ x, C.δ x = 0) (x : Change k V) :
    (localized C h).δ x = 0 := by
  obtain ⟨z,rfl⟩ := eval_surjective k V x
  have hz : each C.δ z = 0 := Finsupp.ext (fun n => hd (z n))
  change deltaL C h _ = _
  rw [← eval_d,hz,map_zero]

theorem unit_injective (ht : Function.Injective C.T) : Function.Injective (unitMap C h).f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,hn⟩ := unit_kernel C h _ hx
  induction n with
  | zero => rw [pow_zero] at hn; exact hn
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply] at hn
    exact ih (ht (hn.trans (map_zero _).symm))

/-- A nondivisible vector in degree zero supplies poles of every exact order. -/
theorem exact_pole (hd : ∀ x, C.δ x = 0) (ht : Function.Injective C.T)
    (u : V) (hu : u ∈ C.gr 0) (hu' : ∀ x, C.T x ≠ u) (m : ℕ) :
    ∃ a : H (gamma C h) (1 - 2*((m+1:ℕ):ℤ)),
      powerH (gamma C h) m a ≠ 0 ∧ powerH (gamma C h) (m+1) a = 0 := by
  let y : Change k V := (T (-((m+1:ℕ):ℤ)) : LP k) ⊗ₜ[k[X]] u
  have e : ((localized C h).T ^ (m+1)) y = (unitMap C h).f u := cancel_pole C h _ _
  have hy : (y,0) ∈ (gamma C h).gr (1 - 2*((m+1:ℕ):ℤ)) :=
    (fiber_grade _ _ _).mpr ⟨pole_degree C h (m+1) (by simpa),Submodule.zero_mem _⟩
  obtain ⟨z,hz⟩ := realize _ hy (by
    rw [fiber_d,local_zero_d C h hd,map_zero,add_zero,neg_zero,map_zero]; rfl)
  refine ⟨cls _ z,?_,?_⟩
  · rw [ne_eq,powerH_zero,hz,fiber_power]
    rintro ⟨⟨b,x⟩,_,hx⟩
    rw [fiber_d,local_zero_d C h hd,zero_add] at hx
    have hx' : -(unitMap C h).f x = ((localized C h).T ^ m) y := congrArg Prod.fst hx
    apply hu' (-x)
    apply unit_injective C h ht
    rw [(unitMap C h).linear,map_neg,hx',← Module.End.mul_apply,← pow_succ',e]
  · rw [powerH_zero,hz,fiber_power,e]
    refine ⟨(0,-u),(fiber_grade _ _ _).mpr ⟨Submodule.zero_mem _,?_⟩,?_⟩
    · rw [show 1 - 2*((m+1:ℕ):ℤ) + 2*((m+1:ℕ):ℤ) - 1 = 0 by omega]
      exact Submodule.neg_mem _ hu
    · rw [fiber_d,map_zero,zero_add,map_neg,neg_neg,hd,map_zero]

end
end GLCSpectral.Koszul.Telescope
