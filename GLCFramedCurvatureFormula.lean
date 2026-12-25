import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Matrix.Basic

namespace GLCJet.FramedCurvature
noncomputable section
set_option autoImplicit false
set_option warningAsError true

variable (k : Type*) [CommRing k] (σ : Type*) {m : Type*} [Fintype m]

def dMatrix (i : σ) (M : Matrix m m (MvPolynomial σ k)) : Matrix m m (MvPolynomial σ k) :=
  M.map (MvPolynomial.pderiv i)

def mixedCurvature (i j : σ) (U V : Matrix m m (MvPolynomial σ k)) :=
  dMatrix k σ i V - dMatrix k σ j U + (U*V - V*U)

end
end GLCJet.FramedCurvature
