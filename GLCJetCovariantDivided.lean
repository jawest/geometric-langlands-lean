import GLCJetBivariateDivided

open Finset Function TrivSqZeroExt GLCJet.FramedCurvature.Framed
namespace GLCJet.DividedPower
open FramedCurvature
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {m : Type} [Fintype m]

def covariant (k : Fin 2) (U : Mat m) (n : ℕ) (z : Vec m) : Vec m :=
  weight n • ((direction k U : Vec m → Vec m)^[n]) z

omit [Fintype m] in
private theorem left_right (a : P) (z : Vec m) : (left a : Extension m) * right z = right (a • z) := by
  apply TrivSqZeroExt.ext <;> simp [left,right,fst_mul,snd_mul,op_smul_eq_smul]

omit [Fintype m] in
private theorem left_qsmul (q : ℚ) (a : P) : q • (left a : Extension m) = left (q • a) := by
  apply TrivSqZeroExt.ext <;> simp [left, fst_smul, snd_smul]

omit [Fintype m] in
private theorem right_qsmul (q : ℚ) (z : Vec m) : q • (right z : Extension m) = right (q • z) := by
  apply TrivSqZeroExt.ext <;> simp [right, fst_smul, snd_smul]

theorem covariant_smul (k : Fin 2) (U : Mat m) (n : ℕ) (a : P) (z : Vec m) :
    covariant k U n (a • z) =
      ∑ ij ∈ antidiagonal n,
        iterate (MvPolynomial.pderiv k) ij.1 a • covariant k U ij.2 z := by
  have H := iterate_mul (extensionDeriv k U) n (left a) (right z)
  rw [left_right] at H
  simp only [iterate, extension_iterate_left, extension_iterate_right,
    left_qsmul, right_qsmul, left_right] at H
  have J := congrArg (sndHom P (Vec m)) H
  simpa only [map_sum, sndHom_apply, right, covariant, iterate] using J

end
end GLCJet.DividedPower
