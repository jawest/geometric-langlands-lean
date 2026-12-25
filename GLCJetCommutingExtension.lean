import GLCJetSquareZeroCovariant
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

open Function TensorProduct TrivSqZeroExt MvPolynomial GLCJet.FramedCurvature.Framed
namespace GLCJet.FramedCurvature
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
variable {m : Type} [Fintype m] [DecidableEq m]

theorem partials_commute (i j : Fin 2) (p : P) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a l ha =>
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp_all [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,Pi.single_apply,add_comm,add_left_comm,add_assoc]

/-- Flatness of the ordinary connection gives a pair of commuting honest
derivations on the square-zero extension. -/
theorem extension_commute (U V : Mat m)
    (h : GLCCurveFlat.Flat (connection U V) (rule U V)) :
    Function.Commute (extensionDeriv 0 U) (extensionDeriv 1 V) := by
  intro a
  apply TrivSqZeroExt.ext
  · rw [extension_fst,extension_fst,extension_fst,extension_fst]
    exact partials_commute 0 1 a.fst
  · rw [extension_snd,extension_snd,extension_snd,extension_snd]
    exact ((flat_iff_directions_commute U V).mp h) a.snd

theorem extension_iteration_commutes (U V : Mat m)
    (h : GLCCurveFlat.Flat (connection U V) (rule U V)) (a b : ℕ) :
    Function.Commute ((extensionDeriv 0 U : Extension m → Extension m)^[a])
      ((extensionDeriv 1 V : Extension m → Extension m)^[b]) :=
  Function.Commute.iterate_iterate (extension_commute U V h) a b

end
end GLCJet.FramedCurvature
