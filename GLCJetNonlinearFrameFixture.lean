import GLCJetNonlinearEndpointFixture

open MvPolynomial TrivSqZeroExt GLCJet.TripleCoordinates GLCJet.TaylorSquare
open scoped GLCJet.TripleCoordinates
namespace GLCJet.NonlinearEndpointFixture
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000

local notation "B" => Box ℚ
local notation "s" => Xstep ℚ
local notation "t" => Ystep ℚ
local notation "x" => (X (0 : Fin 1) : A ℚ (Fin 1))

def xsource : B := sample (Ideal.Quotient.mk _ (p0 ℚ (Fin 1) x))
def xmiddle : B := sample (Ideal.Quotient.mk _ (p1 ℚ (Fin 1) x))
def xtarget : B := sample (Ideal.Quotient.mk _ (p2 ℚ (Fin 1) x))

/-- The first two covariant Taylor coefficients for d + du pulled
back along u = x + x² at x = 1 are 3 and 11/2. -/
def longTaylor (d : B) : B := 1 + c 3*d + c (11/2)*d^2

def shortTaylor (a d : B) : B := 1 + (1 + c 2*a)*d

def mixed (z : B) : ℚ := z.snd.snd

theorem long_frame_matches_u :
    longTaylor (xtarget - xsource) = 1+s+t+s*t := by
  simp only [xtarget, xsource, read_x0, read_x2]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    norm_num [longTaylor, δ₀₁, δ₁₂, c, Xstep, Ystep, fst_mul, snd_mul,
      op_smul_eq_smul, smul_eq_mul, pow_two]

theorem linearizing_loses_mixed :
    mixed (longTaylor (c (1/3)*(s+t))) = 11/9 := by
  norm_num [mixed, longTaylor, c, Xstep, Ystep, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul, pow_two]

theorem correct_middle_mixed :
    mixed (shortTaylor xsource (xmiddle - xsource) *
      shortTaylor xmiddle (xtarget - xmiddle)) = 1 := by
  simp only [xtarget, xmiddle, xsource, read_x0, read_x1, read_x2]
  norm_num [mixed, shortTaylor, δ₀₁, δ₁₂, c, Xstep, Ystep, fst_mul, snd_mul,
    op_smul_eq_smul, smul_eq_mul]

theorem frozen_middle_loses_mixed :
    mixed (shortTaylor xsource (xmiddle - xsource) *
      shortTaylor xsource (xtarget - xmiddle)) = 7/9 := by
  simp only [xtarget, xmiddle, xsource, read_x0, read_x1, read_x2]
  norm_num [mixed, shortTaylor, δ₀₁, δ₁₂, c, Xstep, Ystep, fst_mul, snd_mul,
    op_smul_eq_smul, smul_eq_mul]

theorem reversed_frame_inverse : (1+s+t+s*t)*(1-s-t+s*t) = 1 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    norm_num [Xstep, Ystep, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul]

end
end GLCJet.NonlinearEndpointFixture
