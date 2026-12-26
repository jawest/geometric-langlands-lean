import GLCJetGraphHorizontal
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace GLCJet.GraphShear.Example
open KaehlerDifferential MvPolynomial Diagonal
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

abbrev A := MvPolynomial Unit ℚ
def x : A := X ()
def H : Matrix (Fin 2) (Fin 2) A := !![1,0;x,0]
def V : Matrix (Fin 2) (Fin 2) (Ω[A⁄ℚ]) := !![0,0; -D ℚ A x,0]

theorem singular : H ≠ 0 ∧ ¬ IsUnit H := by
  constructor
  · intro h
    have he := congrArg (fun Z => Z 0 0) h
    exact one_ne_zero (show (1:A) = 0 from he)
  · intro h
    have e : H * H = H * 1 := by
      rw [mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 := h.mul_right_inj.mp e
    exact zero_ne_one (show (0:A) = 1 from congrArg (fun Z => Z 1 1) h1)

theorem dx_ne : D ℚ A x ≠ 0 := by
  intro h
  have e := congrArg (pderiv () : Derivation ℚ A A).liftKaehlerDifferential h
  rw [Derivation.liftKaehlerDifferential_comp_D, x, pderiv_X_self, map_zero] at e
  exact one_ne_zero e

theorem horizontal : ∀ i j, errorForm ℚ A 0 V H i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [errorForm, H, V, Fin.sum_univ_two]

theorem signed_control : errorForm ℚ A 0 0 H 1 0 = D ℚ A x ∧ errorForm ℚ A 0 0 H 1 0 ≠ 0 := by
  have e : errorForm ℚ A 0 0 H 1 0 = D ℚ A x := by simp [errorForm, H]
  exact ⟨e, e.symm ▸ dx_ne⟩

def sumFirst (W : Matrix (Fin 2) (Fin 2) (Ω[A⁄ℚ])) :=
  block (first ℚ A (0 : Matrix (Fin 2) (Fin 2) _)) (first ℚ A W)

theorem graph_check :
    change (H.map (left ℚ A)) (H.map (right ℚ A)) (sumFirst V) = sumFirst V ∧
    change (H.map (left ℚ A)) (H.map (right ℚ A)) (sumFirst 0) ≠ sumFirst 0 := by
  refine ⟨(first_fixed_iff ℚ A 0 V H).mpr horizontal, fun h => ?_⟩
  exact signed_control.2 ((first_fixed_iff ℚ A 0 0 H).mp h 1 0)
end
end GLCJet.GraphShear.Example
