import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Algebra.Algebra.Rat

open TrivSqZeroExt
namespace GLCJet.EtaleAugmentation.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true

abbrev DualQ := TrivSqZeroExt ℚ ℚ

/-- Over the dual numbers the ramified equation X = u² has no lift
of the closed root u = 0 along X = ε. -/
theorem ramified_square_no_lift :
    ¬ ∃ u : DualQ, u.fst = 0 ∧ u^2 = (⟨0,1⟩ : DualQ) := by
  rintro ⟨u,h₀,h⟩
  rw [pow_two] at h
  have e := congrArg (fun a : DualQ => a.snd) h
  change (u*u).snd = 1 at e
  simp [snd_mul,h₀,op_smul_eq_smul] at e

end
end GLCJet.EtaleAugmentation.Test
