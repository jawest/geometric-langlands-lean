import GLCSpectralTestPeriod

/-! # Iterating the degree-two isomorphism and reflecting it through a quasi-isomorphism -/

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

/-- Change the integer expression for the output degree using representatives. -/
theorem bijective_by_cycles {n : ℕ} {j : ℤ} (e : i+2*n = j) (f : H C i → H C j)
    (hf : ∀ z : Z C i, ∃ w : Z C j, f (cls C z) = cls C w ∧
      readZ C w = (C.T ^ n) (readZ C z)) (hb : Function.Bijective f) :
    Function.Bijective (powerH C (i := i) n) := by
  subst j
  have h : powerH C (i := i) n = f := by
    funext x
    obtain ⟨z,rfl⟩ := cls_surjective C i x
    obtain ⟨w,hw,ew⟩ := hf z
    rw [hw,powerH_cls]
    exact congrArg (cls C) (read_injective _ _ ((read_power C n z).trans ew.symm))
  rwa [h]

theorem powers_bijective (h : Periodic C) (i : ℤ) (n : ℕ) :
    Function.Bijective (powerH C (i := i) n) := by
  induction n with
  | zero =>
    refine bijective_by_cycles C (by omega) id ?_ Function.bijective_id
    intro z
    exact ⟨z,rfl,by rw [pow_zero];rfl⟩
  | succ n ih =>
    refine bijective_by_cycles C (j := i+2*n+2) (by omega)
      (periodH C _ ∘ powerH C n) ?_ ((h _).comp ih)
    intro z
    refine ⟨powerZ C 1 (powerZ C n z),?_,?_⟩
    · change powerH C 1 (powerH C n (cls C z)) = _
      rw [powerH_cls,powerH_cls]
    · rw [read_power,read_power,pow_one,pow_succ' C.T n,Module.End.mul_apply]

theorem period_reflect {B : Data k W} (f : Morph C B)
    (e : QuasiIso (induced f)) (hb : Periodic B) : Periodic C := by
  have h := (qis_onH C f).mp e
  intro j
  apply (Function.Bijective.of_comp_iff' (h (j+2)) _).mp
  have a : onH f (j+2) ∘ periodH C j = periodH B j ∘ onH f j :=
    funext (fun x => power_natural C f 1 x)
  rw [a]
  exact (hb _).comp (h _)

end
end GLCSpectral.Koszul.Telescope
