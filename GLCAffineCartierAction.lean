import GLCAffineCartierInversion

/-!
# Laurent scalars on the localized modules

Write the localized action explicitly, so both chart structures can
be used without changing the underlying polynomial module instances.
-/

open Polynomial GLCAffineOperator
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable {k : Type u} [Field k] {p : ℕ}
local notation "B" => AwayX k
local notation "j" => algebraMap k[X] (AwayX k)
local notation "D" => derivAwayX k
local notation "Sₓ" => Submonoid.powers (X : k[X])

variable {M N : Type u} [AddCommGroup M] [Module k[X] M] [AddCommGroup N] [Module k[X] N]

abbrev Local (k : Type u) [Field k] (M : Type u) [AddCommGroup M] [Module k[X] M] :=
  IsLocalizedModule (Submonoid.powers (X : k[X])) (LinearMap.id : M →ₗ[k[X]] M)

def act (h : Local k M) : B →+* Module.End k[X] M := by
  letI : IsLocalizedModule Sₓ (LinearMap.id : M →ₗ[k[X]] M) := h
  letI : Module B M := IsLocalizedModule.module Sₓ (LinearMap.id : M →ₗ[k[X]] M)
  letI : IsScalarTower k[X] B M :=
    IsLocalizedModule.isScalarTower_module Sₓ (LinearMap.id : M →ₗ[k[X]] M)
  exact (Algebra.lsmul k[X] (A := B) k[X] M).toRingHom

theorem act_polynomial (h : Local k M) (a : k[X]) (m : M) : act h (j a) m = a • m := by
  letI : IsLocalizedModule Sₓ (LinearMap.id : M →ₗ[k[X]] M) := h
  letI : Module B M := IsLocalizedModule.module Sₓ (LinearMap.id : M →ₗ[k[X]] M)
  letI : IsScalarTower k[X] B M :=
    IsLocalizedModule.isScalarTower_module Sₓ (LinearMap.id : M →ₗ[k[X]] M)
  exact IsScalarTower.algebraMap_smul B a m

theorem act_mul (h : Local k M) (a b : B) (m : M) :
    act h (a * b) m = act h a (act h b m) := by rw [map_mul]; rfl

/-- Semilinearity on polynomials determines semilinearity at all poles. -/
theorem move_scalar (h : Local k M) (t : Local k N) (φ : B →+* B) (f : M →+ N)
    (hf : ∀ a : k[X], ∀ m, f (a • m) = act t (φ (j a)) (f m)) (b : B) (m : M) :
    f (act h b m) = act t (φ b) (f m) := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (X : k[X]) b
  have u := ((IsLocalization.Away.algebraMap_pow_isUnit (S := B) (X : k[X]) n).map φ).map (act t)
  apply ((Module.End.isUnit_iff _).mp u).1
  rw [← act_mul, ← map_mul, mul_comm _ b, e, ← map_pow, ← hf,
    ← act_polynomial h, ← act_mul, mul_comm _ b, map_pow, e, act_polynomial, hf]

/-- The given Leibniz operator differentiates arbitrary Laurent scalars. -/
theorem act_leibniz (P : Differential k p) (h : upstairs k p P) (b : B) (m : P.carrier) :
    P.conn.op (act h b m) = act h (D b) m + act h b (P.conn.op m) := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (X : k[X]) b
  rw [← map_pow, mul_comm] at e
  have u := (IsLocalization.Away.algebraMap_pow_isUnit (S := B) (X : k[X]) n).map (act h)
  rw [← map_pow] at u
  have poly (f : k[X]) (x : P.carrier) :
      P.conn.op (act h (j f) x) = act h (D (j f)) x + act h (j f) (P.conn.op x) := by
    rw [derivAwayX_apply_polynomial, act_polynomial, act_polynomial, act_polynomial,
      P.conn.leibniz, derivative'_apply]
  have r := poly a m
  rw [← e, act_mul, poly, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm b, map_add, LinearMap.add_apply, act_mul, act_mul, act_mul] at r
  apply ((Module.End.isUnit_iff _).mp u).1
  rw [map_add]
  exact add_left_cancel (r.trans (by rw [add_comm (act h (j (X ^ n)) _), add_assoc]))

end
end GLCAffineCartier.Punctured
