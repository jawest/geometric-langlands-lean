import GLCJetIteratedLeibniz

open Function Finset TrivSqZeroExt GLCJet.FramedCurvature.Framed
namespace GLCJet.FramedCurvature
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
variable {m : Type} [Fintype m]

def left (a : P) : Extension m := ⟨a,0⟩
def right (z : Vec m) : Extension m := ⟨0,z⟩

theorem extension_left (i : Fin 2) (U : Mat m) (a : P) :
    extensionDeriv i U (left a) = left (MvPolynomial.pderiv i a) := by
  apply TrivSqZeroExt.ext
  · rfl
  · change direction i U 0 = 0
    exact map_zero _

theorem extension_right (i : Fin 2) (U : Mat m) (z : Vec m) :
    extensionDeriv i U (right z) = right (direction i U z) := by
  apply TrivSqZeroExt.ext
  · change MvPolynomial.pderiv i (0:P) = 0
    exact map_zero _
  · rfl

theorem extension_iterate_left (i : Fin 2) (U : Mat m) (n : ℕ) (a : P) :
    ((extensionDeriv i U : Extension m → Extension m)^[n]) (left a) =
      left (((MvPolynomial.pderiv i : P → P)^[n]) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,extension_left]

theorem extension_iterate_right (i : Fin 2) (U : Mat m) (n : ℕ) (z : Vec m) :
    ((extensionDeriv i U : Extension m → Extension m)^[n]) (right z) =
      right (((direction i U : Vec m → Vec m)^[n]) z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,extension_right]

omit [Fintype m] in
private theorem left_mul_right (a : P) (z : Vec m) :
    (left a : Extension m) * right z = right (a • z) := by
  apply TrivSqZeroExt.ext <;> simp [left,right,fst_mul,snd_mul,op_smul_eq_smul]

/-- Iterated covariant differentiation satisfies the ordinary binomial
Leibniz formula on module coefficients. -/
theorem covariant_iterate_smul (i : Fin 2) (U : Mat m) (n : ℕ) (a : P) (z : Vec m) :
    ((direction i U : Vec m → Vec m)^[n]) (a • z) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 •
        (((MvPolynomial.pderiv i : P → P)^[ij.1]) a •
          ((direction i U : Vec m → Vec m)^[ij.2]) z) := by
  have H := deriv_iterate_mul (extensionDeriv i U) n (left a) (right z)
  rw [left_mul_right, extension_iterate_right] at H
  simp only [extension_iterate_left, extension_iterate_right, left_mul_right] at H
  have J := congrArg (sndHom P (Vec m)) H
  change (sndHom P (Vec m)) (right _) =
    (sndHom P (Vec m)) (∑ ij ∈ antidiagonal n, _) at J
  simpa only [map_sum,map_nsmul,right,sndHom_apply] using J

end
end GLCJet.FramedCurvature
