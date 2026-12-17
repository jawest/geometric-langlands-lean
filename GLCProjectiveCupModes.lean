import GLCProjectiveCupCochains
import Mathlib.Algebra.TrivSqZeroExt

/-! Pack the degree-zero constant and degree-two log class as the trivial square-zero extension of k by k. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cup
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "L" => LaurentPolynomial k
local notation "H" => TrivSqZeroExt k k

def includeModes : H →ₗ[k] Cochains k where
  toFun x := (diagonal k x.fst, 0, Rigid.pole k x.snd)
  map_add' x y := Prod.ext (map_add (diagonal k) x.fst y.fst)
    (Prod.ext (zero_add _).symm (map_add (Rigid.pole k) x.snd y.snd))
  map_smul' a x := Prod.ext (map_smul (diagonal k) a x.fst)
    (Prod.ext (smul_zero _).symm (map_smul (Rigid.pole k) a x.snd))

def coeff : Cochains k →ₗ[k] H where
  toFun x := (Rigid.atZero k x.1, residue k x.2.2)
  map_add' _ _ := TrivSqZeroExt.ext (map_add (Rigid.atZero k) _ _) (map_add (residue k) _ _)
  map_smul' _ _ := TrivSqZeroExt.ext (map_smul (Rigid.atZero k) _ _) (map_smul (residue k) _ _)

theorem coeff_d (x : Cochains k) : coeff k (d k x) = 0 :=
  TrivSqZeroExt.ext (map_zero (Rigid.atZero k)) (Rigid.trace_boundary k _)

theorem closed (a : H) : d k (includeModes k a) = 0 :=
  Prod.ext rfl (Prod.ext (diagonal_closed k a.fst) (map_zero (dOne k)))

theorem coeff_include (a : H) : coeff k (includeModes k a) = a :=
  TrivSqZeroExt.ext (Rigid.augment k a.fst) (Rigid.trace_pole k a.snd)

theorem include_origin (a : H) : Rigid.atZero k (includeModes k a).1 = a.fst :=
  Rigid.augment k a.fst

theorem read_modes (a : H) :
    read k (includeModes k a) =
    (algebraMap k P a.fst, (0, 0), algebraMap k L a.snd * T (-1)) := by
  refine Prod.ext (diagonal_apply k a.fst) (Prod.ext
    (map_zero ((overlapCoordinate k).prodCongr (charts k))) ?_)
  change overlapCoordinate k (Rigid.pole k a.snd) = _
  rw [Rigid.pole_apply, map_smul, dlog, LinearEquiv.apply_symm_apply, Algebra.smul_def]

theorem include_mul (a b : H) :
    includeModes k (a*b) = cup k (includeModes k a) (includeModes k b) := by
  apply (read k).injective
  rw [read_cup, read_modes, read_modes, read_modes]
  have h : (a*b).snd = a.fst * b.snd + a.snd * b.fst := rfl
  simp only [multiply, TrivSqZeroExt.fst_mul, h, map_add, map_mul, AlgHom.commutes, map_zero,
    zero_mul, mul_zero, add_zero, sub_zero]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

theorem unit (x : Cochains k) :
    cup k (includeModes k 1) x = x ∧ cup k x (includeModes k 1) = x := by
  constructor <;> apply (read k).injective <;>
    simp only [read_cup, read_modes, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, multiply,
      map_one, map_zero, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, sub_zero]

open Cartier.Augmentation

theorem inclusion_components (a : H) :
    includeModes k a =
      ((chain (Rigid.includeModes k)).f 0 a.fst, 0, (chain (Rigid.includeModes k)).f 2 a.snd) :=
  rfl

theorem inclusion_quasi : QuasiIso (chain (Rigid.includeModes k)) := by
  change QuasiIso (Rigid.full k).inv
  infer_instance

end
end GLC1.ProjectiveLine.Cup
