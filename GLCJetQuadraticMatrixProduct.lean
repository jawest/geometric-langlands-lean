import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

open scoped BigOperators
namespace GLCJet.PolyCoordinates.Quadratic
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
variable {R : Type*} [CommRing R]
variable {m : Type*} [Fintype m]

/-- Each entry lies in the specified power of the ideal. -/
def Order (I : Ideal R) (n : ℕ) (M : Matrix m m R) : Prop :=
  ∀ i j, M i j ∈ I^n

theorem order_mul (I : Ideal R) {p q : ℕ} {U V : Matrix m m R}
    (hU : Order I p U) (hV : Order I q V) : Order I (p+q) (U*V) := by
  intro i j
  rw [Matrix.mul_apply, pow_add]
  exact Submodule.sum_mem _ (fun a _ => Ideal.mul_mem_mul (hU i a) (hV a j))

omit [Fintype m] in
theorem order_zero (I : Ideal R) (hI : I^3 ≤ ⊥) {n : ℕ} (hn : 3 ≤ n)
    {M : Matrix m m R} (hM : Order I n M) : M = 0 := by
  ext i j
  change M i j = 0
  exact Ideal.mem_bot.mp (hI ((Ideal.pow_le_pow_right hn) (hM i j)))

variable [DecidableEq m]

/-- The exact multiplication law for two second-order transports when
the coefficient ideal is cube-zero. D is the middle-endpoint first
Taylor correction, which enters at order two. The order of L and M
is preserved; no matrix commutation is used. -/
theorem product_to_order_two (I : Ideal R) (hI : I^3 ≤ ⊥)
    (L M Q S D : Matrix m m R)
    (hL : Order I 1 L) (hM : Order I 1 M) (hQ : Order I 2 Q)
    (hS : Order I 2 S) (hD : Order I 2 D) :
    (1+L+Q)*(1+M+S+D) = 1+L+M+Q+S+D+L*M := by
  have ls := order_zero I hI (by decide : 3 ≤ 1+2) (order_mul I hL hS)
  have ld := order_zero I hI (by decide : 3 ≤ 1+2) (order_mul I hL hD)
  have qm := order_zero I hI (by decide : 3 ≤ 2+1) (order_mul I hQ hM)
  have qs := order_zero I hI (by decide : 3 ≤ 2+2) (order_mul I hQ hS)
  have qd := order_zero I hI (by decide : 3 ≤ 2+2) (order_mul I hQ hD)
  simp only [mul_add,add_mul,one_mul,mul_one,ls,ld,qm,qs,qd,add_zero]
  abel

end
end GLCJet.PolyCoordinates.Quadratic
