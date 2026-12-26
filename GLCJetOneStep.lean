import GLCJetQuadraticUnits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! One-direction multiplication in a cube-zero ideal. The derivative
correction comes from the change of coefficient at the middle point. -/
namespace GLCJet.OneStep
open PolyCoordinates.Quadratic
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
variable {R S m : Type*} [CommRing R] [CommRing S] [Fintype m] [DecidableEq m]

def jet (s : R) (U Q : Matrix m m R) := 1 + s • U + s^2 • Q

theorem map_jet (f : R →+* S) (s : R) (U Q : Matrix m m R) :
    f.mapMatrix (jet s U Q) = jet (f s) (f.mapMatrix U) (f.mapMatrix Q) := by
  have h (t : R) (V : Matrix m m R) : f.mapMatrix (t • V) = f t • f.mapMatrix V := by
    ext i j
    exact map_mul f t (V i j)
  rw [jet, jet, map_add, map_add, map_one, h, h, map_pow]

theorem unit (I : Ideal R) (hi : I^3 ≤ ⊥) {s : R} (hs : s ∈ I)
    (U Q : Matrix m m R) : IsUnit (jet s U Q) := by
  have h : Order I 1 (s • U + s^2 • Q) := by
    intro i j
    rw [pow_one,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    exact add_mem (Ideal.mul_mem_right _ _ hs)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem I hs 2 (by decide)))
  rw [jet,add_assoc]
  exact (onePlusUnit I hi _ h).isUnit

theorem compose (I : Ideal R) (hi : I^3 ≤ ⊥) {s t : R} (hs : s ∈ I) (ht : t ∈ I)
    (U V Q W D : Matrix m m R)
    (hU : ∀ i j, V i j - U i j - s * D i j ∈ I^2)
    (hQ : ∀ i j, W i j - Q i j ∈ I)
    (hD : Q + Q = D + U*U) :
    jet s U Q * jet t V W = jet (s+t) U Q := by
  have h1 : t • V = t • U + (s*t) • D := by
    ext i j
    have h : t * (V i j - U i j - s * D i j) = 0 := by
      apply Ideal.mem_bot.mp
      apply hi
      rw [show I^3 = I * I^2 by rw [pow_succ',sq]]
      exact Ideal.mul_mem_mul ht (hU i j)
    simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    linear_combination h
  have h2 : t^2 • W = t^2 • Q := by
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_eq_zero, ← mul_sub]
    apply Ideal.mem_bot.mp
    apply hi
    rw [pow_succ (n := 2)]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ht 2) (hQ i j)
  have pos {a : R} {n : ℕ} (ha : a ∈ I^n) (M : Matrix m m R) : Order I n (a • M) :=
    fun i j => Ideal.mul_mem_right _ _ ha
  have prod := product_to_order_two I hi (s • U) (t • U) (s^2 • Q) (t^2 • Q) ((s*t) • D)
    (pos (by rwa [pow_one]) _) (pos (by rwa [pow_one]) _)
    (pos (Ideal.pow_mem_pow hs 2) _) (pos (Ideal.pow_mem_pow ht 2) _)
    (pos (by rw [sq];exact Ideal.mul_mem_mul hs ht) _)
  have h3 : (s+t)^2 • Q = s^2 • Q + t^2 • Q + (s*t) • (D + U*U) := by
    rw [← hD,show (s+t)^2 = s^2 + t^2 + (s*t+s*t) by ring,
      add_smul,add_smul,add_smul,smul_add]
  unfold jet
  rw [h1,h2,show 1 + (t • U + (s*t) • D) + t^2 • Q =
    1 + t • U + t^2 • Q + (s*t) • D by abel,prod,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,h3,smul_add,add_smul]
  abel
end
end GLCJet.OneStep
