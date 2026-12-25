import GLCJetQuadraticMatrixProduct
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace GLCJet.PolyCoordinates.Quadratic
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

variable {R : Type*} [CommRing R]
variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
theorem order_one_cube (I : Ideal R) (hI : I^3 ≤ ⊥) (M : Matrix m m R)
    (hM : Order I 1 M) :
    M*M*M = 0 :=
  order_zero I hI (by decide : 3 ≤ (1+1)+1) (order_mul I (order_mul I hM hM) hM)

/-- In an order-two transport any matrix equal to one modulo a
cube-zero ideal is genuinely invertible, with the finite inverse
having the required negative linear term. -/
def onePlusUnit (I : Ideal R) (hI : I^3 ≤ ⊥) (M : Matrix m m R)
    (hM : Order I 1 M) : Matrix.GeneralLinearGroup m R where
  val := 1+M
  inv := 1-M+M*M
  val_inv := by
    calc
      _ = 1+(M*M*M) := by noncomm_ring
      _ = 1 := by
        have hz := order_one_cube I hI M hM
        rw [hz,add_zero]
  inv_val := by
    calc
      _ = 1+(M*M*M) := by noncomm_ring
      _ = 1 := by rw [order_one_cube I hI M hM,add_zero]

theorem onePlusUnit_read (I : Ideal R) (hI : I^3 ≤ ⊥) (M : Matrix m m R)
    (hM : Order I 1 M) :
    (onePlusUnit I hI M hM).val = 1+M ∧
      ((onePlusUnit I hI M hM)⁻¹).val = 1-M+M*M := ⟨rfl,rfl⟩

end
end GLCJet.PolyCoordinates.Quadratic
