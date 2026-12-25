import GLCJetCocycleLeadingDifference

open MvPolynomial GLCJet.TripleCoordinates
namespace GLCJet.CoefficientJet
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 512
variable (k : Type u) [CommRing k] (σ : Type v)

local notation "P" => MvPolynomial σ (A k σ)
local notation "I" => varsIdeal (A k σ) σ

theorem finiteCocycle_restrict (m n : ℕ) (hm : m ≤ n) (p : P)
    (hp : finiteCocycle k σ n p) : finiteCocycle k σ m p := by
  unfold finiteCocycle at hp ⊢
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  exact (Ideal.pow_le_pow_right (Nat.succ_le_succ hm))
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hp)

/-- On a polynomial chart over a rational algebra, two normalized
scalar cocycles on finite jets agreeing through first order agree
in all coefficients through the chosen cutoff. -/
theorem finite_scalar_cocycle_unique [Algebra ℚ k] (n : ℕ)
    (p q : P) (hp : finiteCocycle k σ n p) (hq : finiteCocycle k σ n q)
    (hp0 : p - 1 ∈ I) (hq0 : q - 1 ∈ I)
    (he : p - q ∈ I ^ 2) :
    Ideal.Quotient.mk (I ^ (n+1)) p = Ideal.Quotient.mk _ q := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  induction n with
  | zero =>
    exact (Ideal.pow_le_pow_right (show 0 + 1 ≤ 2 by decide)) he
  | succ n ih =>
    cases n with
    | zero => exact he
    | succ n =>
      apply normalized_cocycle_next_unique k σ _ (by omega) p q hp hq hp0 hq0
      exact ih (finiteCocycle_restrict k σ _ _ (Nat.le_succ _) p hp)
        (finiteCocycle_restrict k σ _ _ (Nat.le_succ _) q hq)

end
end GLCJet.CoefficientJet
