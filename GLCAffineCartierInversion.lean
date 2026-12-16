import GLCAffineCartierLaurent

/-!
# Coordinate inversion on the punctured Cartier chart

Write B = k[X,X⁻¹] for the actual localization. The inverse chart uses
Y = X⁻¹, hence ∂_Y = −X² ∂_X when expressed in the X chart.
-/

open Polynomial GLCAffineOperator
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable (k : Type u) [Field k]
local notation "B" => AwayX k
local notation "j" => algebraMap k[X] (AwayX k)
local notation "D" => derivAwayX k
local notation "u₀" => IsLocalization.Away.invSelf (S := AwayX k) (X : k[X])

def inversion : B →+* B :=
  IsLocalization.Away.lift (X : k[X]) (g := (aeval u₀).toRingHom) (by
    change IsUnit (aeval u₀ X)
    rw [aeval_X]
    exact isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (IsLocalization.Away.mul_invSelf X)))

local notation "σ" => inversion k

theorem inversion_polynomial (a : k[X]) : σ (j a) = aeval u₀ a :=
  IsLocalization.Away.lift_eq _ _ _

theorem inversion_C (c : k) : σ (j (C c)) = j (C c) := by
  rw [inversion_polynomial, aeval_C, C_eq_algebraMap, IsScalarTower.algebraMap_apply k k[X] B]

theorem inversion_X : σ (j X) = u₀ := by rw [inversion_polynomial, aeval_X]

theorem inversion_invX : σ u₀ = j X := by
  apply ((IsLocalization.Away.algebraMap_isUnit (S := B) (X : k[X])).map (σ)).mul_right_inj.mp
  rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one, inversion_X,
    mul_comm, IsLocalization.Away.mul_invSelf]

private theorem laurent_ext {f g : B →+* B}
    (hc : ∀ c : k, f (j (C c)) = g (j (C c))) (hx : f (j X) = g (j X)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (X : k[X])) (Polynomial.ringHom_ext hc hx)

theorem inversion_involutive : Function.Involutive (σ) := by
  have e : (σ).comp (σ) = RingHom.id B := laurent_ext k
    (fun c => by simp only [RingHom.comp_apply, inversion_C, RingHom.id_apply])
    (by simp only [RingHom.comp_apply, inversion_X, inversion_invX, RingHom.id_apply])
  exact fun x => DFunLike.congr_fun e x

theorem inversion_substitute (p : ℕ) (x : B) :
    σ (substitute k p x) = substitute k p (σ x) := by
  have e : (σ).comp (substitute k p) = (substitute k p).comp (σ) := by
    apply laurent_ext
    · intro c
      simp only [RingHom.comp_apply, inversion_C, substitute_polynomial, expand_C]
    · simp only [RingHom.comp_apply, inversion_X, substitute_inverse,
        substitute_polynomial, expand_X, map_pow]
  exact DFunLike.congr_fun e x

/-- A Laurent element is built from polynomials and the inverse coordinate. -/
theorem laurent_induction {P : B → Prop} (a : B)
    (poly : ∀ f, P (j f)) (inv : P u₀) (mul : ∀ b c, P b → P c → P (b * c)) : P a := by
  obtain ⟨n, f, e⟩ := IsLocalization.Away.surj (X : k[X]) a
  have h : P (u₀ ^ n) := by
    clear e
    induction n with
    | zero => rw [pow_zero, ← map_one (j)]; exact poly _
    | succ n ih => rw [pow_succ]; exact mul _ _ ih inv
  have eq : j f * u₀ ^ n = a := by
    rw [← e, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  exact eq ▸ mul _ _ (poly f) h

theorem inversion_derivative (a : B) :
    σ (D a) = -(j X ^ 2) * D (σ a) := by
  let P := fun b : B => σ (D b) = -(j X ^ 2) * D (σ b)
  have mul (b c : B) (hb : P b) (hc : P c) : P (b * c) := by
    unfold P at *
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hb, hc]
    ring
  have hx : P (j X) := by
    unfold P
    rw [derivAwayX_apply_X, map_one, inversion_X, derivAwayX_apply_invX, neg_mul_neg,
      ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  apply laurent_induction k (P := P) a _ _ mul
  · intro f
    induction f using Polynomial.induction_on with
    | C c =>
      unfold P
      rw [inversion_C, derivAwayX_apply_polynomial, derivative_C, map_zero, map_zero, mul_zero]
    | add f g hf hg =>
      unfold P at *
      rw [map_add, map_add, map_add, map_add, map_add, hf, hg, mul_add]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, map_mul]
      exact mul _ _ ih hx
  · unfold P
    rw [derivAwayX_apply_invX, map_neg, map_pow, inversion_invX, derivAwayX_apply_X, mul_one]

end
end GLCAffineCartier.Punctured
