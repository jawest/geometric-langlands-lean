import GLCJetMomentOverlap
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.Polynomial.Div

/-! The tautological differential and the actual ring map of the zero section. -/
namespace GLCJet.LineSlTwo.Gr.Moment
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
variable (k : Type u) [Field k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L

theorem dx : KaehlerDifferential.D k L (j (x k)) =
    (-(j (x k))^2) • KaehlerDifferential.D k L (y k) :=
  (KaehlerDifferential.D k L).leibniz_of_mul_eq_one (xy k)

theorem tautological : change k (t k) • KaehlerDifferential.D k L (change k (x k)) =
    j (t k) • KaehlerDifferential.D k L (j (x k)) := by
  rw [change_t,change_x,dx,smul_smul,mul_comm]

theorem zero_kernel :
    RingHom.ker (Polynomial.evalRingHom (0:Polynomial k)) = zeroSection k := by
  ext p
  rw [RingHom.mem_ker,zeroSection,Ideal.mem_span_singleton,t,
    Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
  rfl

end
end GLCJet.LineSlTwo.Gr.Moment
