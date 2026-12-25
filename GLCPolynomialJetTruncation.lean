import GLCPolynomialJetCoordinates

open Algebra TensorProduct
namespace GLCJet.PolyCoordinates
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable (k : Type u) [CommRing k] (σ : Type v)

abbrev I := KaehlerDifferential.ideal k (P k σ)
abbrev J := variablesIdeal k σ

def jetRestrict {m n : ℕ} (h : m ≤ n) :
    (Pair k σ ⧸ I k σ ^ (n+1)) →+* (Pair k σ ⧸ I k σ ^ (m+1)) :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))
def variableRestrict {m n : ℕ} (h : m ≤ n) :
    (Differ k σ ⧸ J k σ ^ (n+1)) →+* (Differ k σ ⧸ J k σ ^ (m+1)) :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

theorem restrict_coordinate {m n : ℕ} (h : m ≤ n) :
    (variableRestrict k σ h).comp (truncatedCoordinateEquiv k σ n).toRingHom =
      (truncatedCoordinateEquiv k σ m).toRingHom.comp (jetRestrict k σ h) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro p
  rfl

theorem truncatedCoordinate_left (n : ℕ) (a : P k σ) :
    truncatedCoordinateEquiv k σ n (Ideal.Quotient.mk _ (lower k σ a)) =
      Ideal.Quotient.mk _ (MvPolynomial.C a) := by
  rw [truncatedCoordinate_repr, diagonalCoordinate_lower]

theorem order_zero_augmentation (r : Differ k σ) :
    r ∈ J k σ ↔ evaluationZero k σ r = 0 := by
  change r ∈ variablesIdeal k σ ↔ evaluationZero k σ r = 0
  rw [← ker_evaluationZero]
  rfl

end
end GLCJet.PolyCoordinates
