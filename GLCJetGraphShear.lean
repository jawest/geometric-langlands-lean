import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Basic

/-! Graph shear on a framed direct sum. Transport has source the right
endpoint and target the left endpoint. None of the identities uses uniqueness
or requires the rectangular map H to be invertible. -/

namespace GLCJet.GraphShear
open Matrix
universe u v w
set_option autoImplicit false
set_option warningAsError true
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {m n : Type w} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def block (U : Matrix m m R) (V : Matrix n n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks U 0 0 V

def shear (H : Matrix n m R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks 1 0 H 1

theorem shear_mul (H K : Matrix n m R) : shear H * shear K = shear (H + K) := by
  simp [shear, fromBlocks_multiply]

theorem shear_cancel (H : Matrix n m R) : shear H * shear (-H) = 1 := by
  rw [shear_mul, add_neg_cancel, shear, fromBlocks_one]

theorem shear_cancel_left (H : Matrix n m R) : shear (-H) * shear H = 1 := by
  rw [shear_mul, neg_add_cancel, shear, fromBlocks_one]

omit [DecidableEq m] [DecidableEq n] in
theorem block_mul (U U' : Matrix m m R) (V V' : Matrix n n R) :
    block U V * block U' V' = block (U * U') (V * V') := by
  simp [block, fromBlocks_multiply]

/-- Conjugate at the two endpoints, with inverse shear on the left. -/
def change (L K : Matrix n m R) (T : Matrix (m ⊕ n) (m ⊕ n) R) :=
  shear (-L) * T * shear K

theorem defect (L K : Matrix n m R) (U : Matrix m m R) (V : Matrix n n R) :
    change L K (block U V) = fromBlocks U 0 (V * K - L * U) V := by
  simp [change, shear, block, fromBlocks_multiply, sub_eq_neg_add]

theorem fixed_iff (L K : Matrix n m R) (U : Matrix m m R) (V : Matrix n n R) :
    change L K (block U V) = block U V ↔ V * K = L * U := by
  rw [defect]
  simp [block, sub_eq_zero]

theorem change_one (H : Matrix n m R) : change H H 1 = 1 := by
  rw [change, Matrix.mul_one, shear_cancel_left]

theorem change_mul (L K N : Matrix n m R) (T T' : Matrix (m ⊕ n) (m ⊕ n) R) :
    change L K T * change K N T' = change L N (T * T') := by
  simp only [change, mul_assoc]
  rw [← mul_assoc (shear K), shear_cancel, one_mul]

theorem map_block (f : R →+* S) (U : Matrix m m R) (V : Matrix n n R) :
    f.mapMatrix (block U V) = block (f.mapMatrix U) (f.mapMatrix V) := by
  change (fromBlocks U 0 0 V).map f = _
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f)]
  rfl

theorem map_shear (f : R →+* S) (H : Matrix n m R) :
    f.mapMatrix (shear H) = shear (H.map f) := by
  change (fromBlocks 1 0 H 1).map f = _
  simp only [shear, fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.map_one _ (map_zero f) (map_one f)]

theorem map_change (f : R →+* S) (L K : Matrix n m R) (T : Matrix (m ⊕ n) (m ⊕ n) R) :
    f.mapMatrix (change L K T) = change (L.map f) (K.map f) (f.mapMatrix T) := by
  have e : (-L).map f = -(L.map f) := by ext; exact map_neg f _
  rw [change, map_mul, map_mul, map_shear, map_shear, e, change]

end GLCJet.GraphShear
