import GLCSpectralTestPeriod

/-! # Lifting a localized cycle after clearing its homogeneous denominator -/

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

variable [Module k[X] V] [IsScalarTower k k[X] V]
  (C : Data k V) (h : ∀ (p : k[X]) x, action C p x = p • x)

theorem clear_cycle {y : Change k V} (hy : y ∈ (localized C h).gr i)
    (dy : (localized C h).δ y = 0) :
    ∃ n : ℕ, ∃ x ∈ C.gr (i+2*n), C.δ x = 0 ∧
      (unitMap C h).f x = ((localized C h).T ^ n) y := by
  obtain ⟨n,a,ha,e⟩ := clear C h y hy
  obtain ⟨m,hm⟩ := unit_kernel C h (C.δ a)
    (by rw [(unitMap C h).chain,e,power_d,dy,map_zero])
  refine ⟨m+n,(C.T ^ m) a,?_,by rw [power_d,hm],?_⟩
  · rw [show i+2*((m+n:ℕ):ℤ) = i+2*n+2*m by omega]
    exact power_degree C _ ha
  · rw [power_map,e,pow_add,Module.End.mul_apply]

theorem clear_class (a : H (localized C h) i) :
    ∃ n : ℕ, ∃ b : H C (i+2*n), onH (unitMap C h) _ b = powerH _ n a := by
  obtain ⟨z,rfl⟩ := cls_surjective _ i a
  obtain ⟨n,x,hx,dx,e⟩ := clear_cycle C h (read_degree _ z) (read_closed _ z)
  obtain ⟨w,rfl⟩ := realize _ hx dx
  refine ⟨n,cls _ w,?_⟩
  rw [onH,cls_map,powerH_cls]
  apply congrArg (cls _)
  apply read_injective
  rw [read_map,read_power,e]

theorem eta_clear (A : Data k W) (a : H (invert A) i) :
    ∃ n : ℕ, ∃ b : H A (i+2*n), onH (eta A) _ b = powerH _ n a := by
  letI := ambient A
  letI := tower A
  exact clear_class A (fun _ _ => rfl) a

end
end GLCSpectral.Koszul.Telescope
