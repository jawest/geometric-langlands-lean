import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Reduction in the commutative polynomial algebra with variables e,f,h in this order. -/
namespace GLCJet.LineSlTwo.Gr
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400

variable (k : Type u) [Field k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "P" => Polynomial k
local notation "T" => Polynomial (Polynomial k)
local notation "e₀" => (MvPolynomial.X (0 : Fin 3) : R)
local notation "f₀" => (MvPolynomial.X (1 : Fin 3) : R)
local notation "h₀" => (MvPolynomial.X (2 : Fin 3) : R)

def quad : R := h₀^2 + 4*f₀*e₀

def normal (a b r : ℕ) : R := e₀^a * f₀^b * h₀^r

/-- Reduction uses only h² = −4fe. The induction retains an arbitrary
normal monomial on the right so the h step lowers immediately. -/
theorem reduce (M : Submodule k R) (hq : ∀ p, p * quad k ∈ M)
    (hw : ∀ a b r : ℕ, r ≤ 1 → normal k a b r ∈ M) (p : R) : p ∈ M := by
  suffices ∀ a b r : ℕ, r ≤ 1 → p * normal k a b r ∈ M by
    simpa [normal] using this 0 0 0 (by decide)
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro a b r hr
    rw [← MvPolynomial.smul_eq_C_mul]
    exact M.smul_mem c (hw a b r hr)
  | add x y hx hy =>
    intro a b r hr
    rw [add_mul]
    exact M.add_mem (hx a b r hr) (hy a b r hr)
  | mul_X x i ih =>
    intro a b r hr
    fin_cases i
    · change x*e₀*normal k a b r ∈ M
      rw [show x*e₀*normal k a b r = x*normal k (a+1) b r by unfold normal; ring]
      exact ih _ _ _ hr
    · change x*f₀*normal k a b r ∈ M
      rw [show x*f₀*normal k a b r = x*normal k a (b+1) r by unfold normal; ring]
      exact ih _ _ _ hr
    · change x*h₀*normal k a b r ∈ M
      rcases show r = 0 ∨ r = 1 by omega with rfl | rfl
      · rw [show x*h₀*normal k a b 0 = x*normal k a b 1 by unfold normal; ring]
        exact ih _ _ _ le_rfl
      · have h := M.sub_mem (hq (x*normal k a b 0))
          (M.smul_mem (4:k) (ih (a+1) (b+1) 0 (by decide)))
        rw [show x*h₀*normal k a b 1 = (x*normal k a b 0)*quad k -
            (4:k) • (x*normal k (a+1) (b+1) 0) by
              rw [MvPolynomial.smul_eq_C_mul,map_ofNat]
              unfold normal quad
              ring]
        exact h

end
end GLCJet.LineSlTwo.Gr
