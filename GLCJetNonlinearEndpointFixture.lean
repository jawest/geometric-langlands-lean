import GLCTriplePolynomialEvaluation
import GLCJetTaylorBoxIdeal

open MvPolynomial TrivSqZeroExt GLCJet.TripleCoordinates GLCJet.TaylorSquare
open scoped GLCJet.TripleCoordinates
namespace GLCJet.NonlinearEndpointFixture
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

local notation "B" => Box ℚ
local notation "s" => Xstep ℚ
local notation "t" => Ystep ℚ

def c : ℚ →+* B := ((inlAlgHom ℚ (Dual ℚ) (Dual ℚ)).comp (inlAlgHom ℚ ℚ ℚ)).toRingHom

def δ₀₁ : B := c (1/3) * s
def δ₁₂ : B := c (1/3) * t - c (2/27) * (s*t)

def steps : Fin 1 ⊕ Fin 1 → B := Sum.elim (fun _ => δ₀₁) (fun _ => δ₁₂)

theorem step_nil (i : Fin 1 ⊕ Fin 1) : steps i ∈ nilIdeal ℚ ℚ := by
  change boxResidue ℚ ℚ (steps i) = 0
  have S : boxResidue ℚ ℚ s = 0 := rfl
  have T : boxResidue ℚ ℚ t = 0 := rfl
  cases i <;> simp only [steps, Sum.elim_inl, Sum.elim_inr, δ₀₁, δ₁₂, map_mul,
    map_sub, S, T, mul_zero, zero_mul, sub_zero]

def start : A ℚ (Fin 1) →+* B := c.comp (MvPolynomial.eval fun _ => 1)

def sample : TJ ℚ (Fin 1) 2 →+* B :=
  evalActual ℚ (Fin 1) start steps 2 _ step_nil (nil_cube ℚ ℚ)

local notation "x" => (X (0 : Fin 1) : A ℚ (Fin 1))

theorem read_x0 : sample (Ideal.Quotient.mk _ (p0 ℚ (Fin 1) x)) = 1 := by
  rw [sample, evalActual_point0]
  simp [start]

theorem read_x1 : sample (Ideal.Quotient.mk _ (p1 ℚ (Fin 1) x)) = 1 + δ₀₁ := by
  rw [sample, evalActual_point1X]
  simp [start, steps]

theorem read_x2 : sample (Ideal.Quotient.mk _ (p2 ℚ (Fin 1) x)) = 1 + δ₀₁ + δ₁₂ := by
  rw [sample, evalActual_point2X]
  simp [start, steps]

/-- The original x-chart recovers the nonlinear lopsided correction
from evaluation on the actual three-point tensor diagonal. -/
theorem read_u012 :
    sample (Ideal.Quotient.mk _ (p0 ℚ (Fin 1) (x+x^2))) = c 2 ∧
    sample (Ideal.Quotient.mk _ (p1 ℚ (Fin 1) (x+x^2))) = c 2+s ∧
    sample (Ideal.Quotient.mk _ (p2 ℚ (Fin 1) (x+x^2))) = c 2+s+t := by
  simp only [map_add, map_pow, read_x0, read_x1, read_x2]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_ofNat]
    norm_num
  all_goals
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      norm_num [δ₀₁, δ₁₂, c, Xstep, Ystep, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul, pow_two]

end
end GLCJet.NonlinearEndpointFixture
