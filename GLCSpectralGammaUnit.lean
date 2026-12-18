import GLCSpectralGammaCone

/-! # The tensor unit, its actual cone fiber and polynomial action -/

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

def unitMap : Morph C (localized C h) :=
  thenMap (start C) (comparison C h)

theorem unit_apply (x : V) : (unitMap C h).f x = (1 : LP k) ⊗ₜ[k[X]] x :=
  comparison_start C h x

abbrev gamma := fiber (unitMap C h)

theorem local_period (x : Change k V) :
    (localized C h).T x = (Polynomial.X : k[X]) • x := by
  change (T 1 : LP k) • x = _
  rw [← Polynomial.toLaurent_X,← algebraMap_eq_toLaurent,IsScalarTower.algebraMap_smul]

theorem unit_kernel (x : V) (hx : (unitMap C h).f x = 0) : ∃ m : ℕ, (C.T ^ m) x = 0 := by
  rw [unit_apply] at hx
  obtain ⟨⟨p,m,rfl⟩,hp⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (Polynomial.X : k[X]))
    (TensorProduct.mk k[X] (LP k) V 1) (m := x)).mp hx
  have a := h (Polynomial.X ^ m) x
  rw [map_pow,action_X] at a
  exact ⟨m,a.trans hp⟩

theorem period_smul (n : ℕ) (x : Change k V) :
    ((localized C h).T ^ n) x = (T (n:ℤ) : LP k) • x := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,T_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,Nat.cast_succ,add_comm (n:ℤ),T_add,mul_smul]
    rfl

theorem local_injective (n : ℕ) : Function.Injective ((localized C h).T ^ n) := by
  intro x y e
  rw [period_smul,period_smul] at e
  have a := congrArg (fun z : Change k V => (T (-(n:ℤ)) : LP k) • z) e
  simpa only [← mul_smul,← T_add,neg_add_cancel,T_zero,one_smul] using a

theorem cancel_pole (n : ℕ) (x : V) :
    ((localized C h).T ^ n) ((T (-(n:ℤ)) : LP k) ⊗ₜ[k[X]] x) = (unitMap C h).f x := by
  rw [unit_apply,period_smul,smul_tmul',smul_eq_mul,← T_add,add_neg_cancel,T_zero]

end
end GLCSpectral.Koszul.Telescope
