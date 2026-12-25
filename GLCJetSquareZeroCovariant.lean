import GLCJetCovariantCommutation
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Tactic.Abel

open Algebra TrivSqZeroExt GLCJet.FramedCurvature.Framed
namespace GLCJet.FramedCurvature
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
variable {m : Type} [Fintype m] [DecidableEq m]
abbrev Extension (m : Type) := TrivSqZeroExt P (Vec m)

/-- Covariant differentiation is an ordinary derivation on the
square-zero extension by the underlying free module. -/
def extensionDeriv (i : Fin 2) (U : Mat m) : Derivation ℚ (Extension m) (Extension m) where
  toFun a := ⟨MvPolynomial.pderiv i a.fst, direction i U a.snd⟩
  map_add' a b := by
    apply TrivSqZeroExt.ext <;> simp
  map_smul' r a := by
    apply TrivSqZeroExt.ext
    · exact (MvPolynomial.pderiv i).map_smul r a.fst
    · exact map_rat_smul (direction i U) r a.snd
  map_one_eq_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  leibniz' a b := by
    apply TrivSqZeroExt.ext
    · change MvPolynomial.pderiv i (a.fst*b.fst) =
        a.fst*MvPolynomial.pderiv i b.fst + b.fst*MvPolynomial.pderiv i a.fst
      rw [Derivation.leibniz]
      rfl
    · let da : Extension m := ⟨MvPolynomial.pderiv i a.fst, direction i U a.snd⟩
      let db : Extension m := ⟨MvPolynomial.pderiv i b.fst, direction i U b.snd⟩
      simp only [smul_eq_mul]
      change direction i U (a*b).snd = ((a * db + b * da : Extension m)).snd
      simp only [snd_mul,snd_add,da,db,fst_mk,snd_mk,op_smul_eq_smul,map_add,direction_smul]
      abel

omit [DecidableEq m] in
theorem extension_fst (i : Fin 2) (U : Mat m) (a : Extension m) :
    (extensionDeriv i U a).fst = MvPolynomial.pderiv i a.fst := rfl
omit [DecidableEq m] in
theorem extension_snd (i : Fin 2) (U : Mat m) (a : Extension m) :
    (extensionDeriv i U a).snd = direction i U a.snd := rfl

omit [DecidableEq m] in
theorem extension_iterate_snd (i : Fin 2) (U : Mat m) (n : ℕ) (a : Extension m) :
    (((extensionDeriv i U : Extension m → Extension m)^[n]) a).snd =
      ((direction i U : Vec m → Vec m)^[n]) a.snd := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',extension_snd,ih]

end
end GLCJet.FramedCurvature
