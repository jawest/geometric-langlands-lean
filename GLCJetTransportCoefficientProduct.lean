import GLCJetTransportConstruction

open Finset Function
namespace GLCJet.OrdinaryTransport
open GLCJet.DividedPower
open GLCJet.FramedCurvature.Framed (Mat Vec direction)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000

def scalarCoefficient (ij : ℕ × ℕ) (a : B) : B :=
  mixed (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) ij.1 ij.2 a

theorem scalarCoefficient_mul (i j : ℕ) (a b : B) :
    scalarCoefficient (i,j) (a*b) =
      ∑ uv ∈ antidiagonal j, ∑ st ∈ antidiagonal i,
        scalarCoefficient (st.1,uv.1) a * scalarCoefficient (st.2,uv.2) b :=
  mixed_mul (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) i j a b

variable {m : Type} [Fintype m]

theorem covariant_sum {ι : Type*} (k : Fin 2) (U : Mat m) (n : ℕ) (s : Finset ι)
    (v : ι → Vec m) : covariant k U n (∑ j ∈ s, v j) = ∑ j ∈ s, covariant k U n (v j) := by
  unfold covariant
  have h : ∀ t : ℕ, ((direction k U : Vec m → Vec m)^[t]) (∑ j ∈ s, v j) =
      ∑ j ∈ s, ((direction k U : Vec m → Vec m)^[t]) (v j) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Function.iterate_succ_apply', ih, map_sum]
  rw [h, Finset.smul_sum]

/-- The ordered mixed coefficient convolution needs no flatness. -/
theorem coefficient_smul (U V : Mat m) (i j : ℕ) (a : B) (v : Vec m) :
    coefficient U V (i,j) (a • v) =
      ∑ uv ∈ antidiagonal j, ∑ st ∈ antidiagonal i,
        scalarCoefficient (st.1,uv.1) a • coefficient U V (st.2,uv.2) v := by
  unfold coefficient scalarCoefficient mixed
  simp only [Prod.fst, Prod.snd]
  rw [covariant_smul, covariant_sum]
  apply Finset.sum_congr rfl
  intro uv _
  exact covariant_smul 0 U i _ _

end
end GLCJet.OrdinaryTransport
