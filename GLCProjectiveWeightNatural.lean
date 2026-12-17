import GLCProjectiveWeightBase

/-! Naturality on both differentials, the two homotopy components, and composition of coefficient homomorphisms. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial
open LaurentPolynomial (T invert)
variable {R : Type u} {S : Type v} {U : Type w} [CommRing R] [CommRing S] [CommRing U]
variable (φ : R →+* S)
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

theorem base_pair (x : P) : base₀ φ x = (x.1.map φ, x.2.map φ) := rfl
theorem base_mid (x : Middle R) : base₁ φ x = (base₂ φ x.1, base₀ φ x.2) := rfl
theorem base_top (x : L) : base₂ φ x = laurent φ x := rfl

theorem change_delta (x : P) : delta S (base₀ φ x) = base₂ φ (delta R x) := by
  rw [base_pair, delta_apply, delta_apply, base_top, map_sub, change_invert, change_chart,
    change_chart]

theorem change_forms (x : P) : forms S (base₀ φ x) = base₂ φ (forms R x) := by
  rw [base_pair, forms_apply, forms_apply, base_top, map_sub, change_invert, change_chart,
    change_chart, Polynomial.map_mul, Polynomial.map_mul, map_X]

theorem change_grad (x : P) : grad S (base₀ φ x) = base₀ φ (grad R x) := by
  simp only [grad_apply, base_pair, derivative_map, Polynomial.map_neg]

theorem change_euler (x : L) : euler S (base₂ φ x) = base₂ φ (euler R x) := by
  apply LaurentPolynomial.ext
  intro n
  rw [euler_coeff, base_top, base_top, coeff_change, coeff_change, euler_coeff, map_mul,
    map_intCast]

theorem change_d₀ (x : P) : d₀ S (base₀ φ x) = base₁ φ (d₀ R x) :=
  Prod.ext (change_delta φ x) (change_grad φ x)

theorem change_d₁ (x : Middle R) : d₁ S (base₁ φ x) = base₂ φ (d₁ R x) := by
  rw [d₁_apply, d₁_apply, base_mid, map_sub, change_euler, change_forms]

theorem change_lift₀ (x : L) : lift₀ S (base₂ φ x) = base₀ φ (lift₀ R x) := by
  apply detect S
  · rw [(split₀ S _).1, change_delta, (split₀ R _).1]
  · rw [(split₀ S _).2, change_anchor, (split₀ R _).2, map_zero]

theorem change_lift₁ (x : L) : lift₁ S (base₂ φ x) = base₀ φ (lift₁ R x) := by
  apply detect_forms S
  rw [split₁, change_forms, split₁, change_res, map_sub, change_pole]

theorem change_h₁ (x : Middle R) : h₁ S (base₁ φ x) = base₀ φ (h₁ R x) :=
  change_lift₀ φ x.1

theorem change_h₂ (x : L) : h₂ S (base₂ φ x) = base₁ φ (h₂ R x) :=
  Prod.ext (map_zero (base₂ φ)).symm (change_lift₁ φ x)

theorem base_id (x : P) (y : Middle R) (z : L) :
    base₀ (RingHom.id R) x = x ∧ base₁ (RingHom.id R) y = y ∧ base₂ (RingHom.id R) z = z := by
  have h (p : P) : base₀ (RingHom.id R) p = p := by simp [base_pair]
  have e (f : L) : base₂ (RingHom.id R) f = f :=
    LaurentPolynomial.ext fun i => coeff_change (RingHom.id R) f i
  exact ⟨h x, Prod.ext (e _) (h _), e z⟩

theorem base_comp (ψ : S →+* U) (x : P) (y : Middle R) (z : L) :
    base₀ (ψ.comp φ) x = base₀ ψ (base₀ φ x) ∧
    base₁ (ψ.comp φ) y = base₁ ψ (base₁ φ y) ∧ base₂ (ψ.comp φ) z = base₂ ψ (base₂ φ z) := by
  have h (p : P) : base₀ (ψ.comp φ) p = base₀ ψ (base₀ φ p) := by
    simp only [base_pair, Polynomial.map_map]
  have e (f : L) : base₂ (ψ.comp φ) f = base₂ ψ (base₂ φ f) := by
    apply LaurentPolynomial.ext
    intro n
    simp only [base_top, coeff_change, RingHom.comp_apply]
  exact ⟨h x, Prod.ext (e _) (h _), e z⟩

end
end GLC1.ProjectiveLine.Weight
