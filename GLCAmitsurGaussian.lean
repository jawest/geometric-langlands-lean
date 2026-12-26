import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Tactic.NormNum

/-! A finite free faithfully flat cover without an algebra retraction.
Constant coefficient of the reduced representative is a unital linear functional. -/
open Polynomial
namespace GLCAmitsurGaussian
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

def poly : ℚ[X] := X ^ 2 + C 1
abbrev B := AdjoinRoot poly
def J : B := AdjoinRoot.root poly

theorem monic : poly.Monic := monic_X_pow_add_C _ (by decide)
theorem degree_two : degree poly = 2 := by
  rw [poly, degree_X_pow_add_C (by decide : 0 < 2)]
  rfl

theorem square : J ^ 2 + 1 = 0 := by
  have h : aeval J poly = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa [poly] using h

theorem no_section : IsEmpty (B →ₐ[ℚ] ℚ) := by
  refine ⟨fun f => ?_⟩
  have h := congrArg f square
  rw [map_add, map_pow, map_one, map_zero] at h
  exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (f J)) zero_lt_one)) h

theorem cover_nontrivial : Nontrivial B :=
  AdjoinRoot.nontrivial poly (by rw [degree_two]; decide)

theorem cover_flat : Module.FaithfullyFlat ℚ B := by
  letI := cover_nontrivial
  letI := monic.free_adjoinRoot
  infer_instance

def coeff : B →ₗ[ℚ] ℚ := (lcoeff ℚ 0).comp (AdjoinRoot.modByMonicHom monic)

theorem coeff_one : coeff 1 = 1 := by
  change (AdjoinRoot.modByMonicHom monic 1).coeff 0 = 1
  rw [← map_one (AdjoinRoot.mk poly), AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff monic).mpr (by rw [degree_one,degree_two]; decide), coeff_one_zero]

theorem coeff_J : coeff J = 0 := by
  change (AdjoinRoot.modByMonicHom monic (AdjoinRoot.mk poly X)).coeff 0 = 0
  rw [AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff monic).mpr (by rw [degree_X,degree_two]; decide), coeff_X_zero]

theorem not_multiplicative : coeff (J * J) ≠ coeff J * coeff J := by
  rw [← pow_two, eq_neg_of_add_eq_zero_left square, map_neg, coeff_one, coeff_J]
  norm_num

end
end GLCAmitsurGaussian
