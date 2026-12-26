import GLCJetEtaleRectangle
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace GLCJet.Rectangle
open OneVariable Translation
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1200
variable {B : Type} [CommRing B]

def upper : Matrix (Fin 2) (Fin 2) B := !![0,1;0,0]
def row (x : B) : Matrix (Fin 2) (Fin 2) B := !![1,x;0,0]

variable [Algebra ℚ B] [Algebra (MvPolynomial (Fin 2) ℚ) B]
  [IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) B]
  [Algebra.FormallyEtale (MvPolynomial (Fin 2) ℚ) B]
local notation "x" => coordinate ℚ B 0
local notation "D" => axis ℚ B 0
local notation "E" => axis ℚ B 1

/-- The 01 entry of the commutator of the matrices is -1.
The moved derivative contributes +1. Freezing the coefficient breaks flatness. -/
theorem noncommuting_control [Nontrivial B] :
    (upper * row x - row x * upper : Matrix (Fin 2) (Fin 2) B) 0 1 = -1 ∧
    (row x).map D = upper ∧
    mixed D E upper (row x) = 0 ∧
    Function.Commute (along D upper) (along E (row x)) ∧
    ¬ Function.Commute (along D upper) (along E (row 0)) := by
  have good : mixed D E upper (row x) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mixed,upper,row,Matrix.mul_apply,Fin.sum_univ_two,axis_coordinate]
  refine ⟨?_,?_,good,(mixed_zero_iff _ _ _ _ (axis_commute ℚ B)).mp good,?_⟩
  · simp [upper,row,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [upper,row,axis_coordinate]
  · intro h
    have bad := congrArg (fun A : Matrix (Fin 2) (Fin 2) B => A 0 1)
      ((mixed_zero_iff _ _ _ _ (axis_commute ℚ B)).mpr h)
    simp [mixed,upper,row,Matrix.mul_apply,Fin.sum_univ_two] at bad

theorem moved_control [Nontrivial B] {R : Type} [CommRing R] (f : B →+* R)
    (n r : ℕ) {s t : R} (hs : s^(n+1) = 0) (ht : t^(r+1) = 0) :
    sumAt (terms D upper) n f s * sumAt (terms E (row x)) r (taylorHom D f n s hs) t =
    sumAt (terms E (row x)) r f t * sumAt (terms D upper) n (taylorHom E f r t ht) s :=
  transport_square D E _ _ (axis_commute ℚ B)
    (noncommuting_control (B := B)).2.2.1 f n r hs ht

end
end GLCJet.Rectangle
