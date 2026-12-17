import Mathlib.Tactic.Module
import GLCProjectiveMatSplit
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Constant GLtwo₂ acts on matrices of vectors by left multiplication and inverse right multiplication. This commutes with every entrywise linear operator. -/

namespace GLC1.ProjectiveLine.MatCup
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

open TwoChart Forms Cech DeRham Sections
variable (k : Type u) [Field k]
local notation "H" => TrivSqZeroExt k k
local notation "C" => Cup.Cochains k

abbrev GLtwo := Matrix.GeneralLinearGroup (Fin 2) k

variable {V : Type v} {W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def left (a : Mat k) (x : Mat V) : Mat V :=
  Matrix.of fun i j => a i 0 • x 0 j + a i 1 • x 1 j

def right (x : Mat V) (a : Mat k) : Mat V :=
  Matrix.of fun i j => a 0 j • x i 0 + a 1 j • x i 1

def act (g : GLtwo k) (x : Mat V) : Mat V := right k (left k g.val x) g.inv

theorem natural (g : GLtwo k) (f : V →ₗ[k] W) (x : Mat V) :
    f.mapMatrix (act k g x) = act k g (f.mapMatrix x) := by
  apply Matrix.ext
  intro i j
  change f (act k g x i j) = act k g (x.map f) i j
  simp only [act, left, right, Matrix.of_apply, Matrix.map_apply, map_add, map_smul]

theorem act_sub (g : GLtwo k) (x y : Mat V) :
    act k g (x-y) = act k g x - act k g y := by
  apply Matrix.ext
  intro i j
  simp only [act, left, right, Matrix.of_apply, Matrix.sub_apply, smul_sub, smul_add]
  abel

theorem act_smul (g : GLtwo k) (a : k) (x : Mat V) :
    act k g (a • x) = a • act k g x := by
  apply Matrix.ext
  intro i j
  simp only [act, left, right, Matrix.of_apply, Matrix.smul_apply, smul_add, smul_smul,
    mul_assoc]
  module

theorem act_zero (g : GLtwo k) : act k g (0 : Mat V) = 0 := by
  simpa only [sub_self] using act_sub k g (0 : Mat V) 0

theorem act_mat (g : GLtwo k) (x : Mat k) : act k g x = g.val * x * g.inv := by
  apply Matrix.ext
  intro i j
  simp only [act, left, right, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
    smul_eq_mul]
  ring

theorem act_modes (g : GLtwo k) (x : Modes k) :
    act k g x = constant k g.val * x * constant k g.inv := by
  have h (a : Mat k) (i j : Fin 2) : constant k a i j = algebraMap k H (a i j) := rfl
  apply Matrix.ext
  intro i j
  simp only [act, left, right, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
    h, Algebra.smul_def]
  ring

theorem act_inc (g : GLtwo k) (a : Modes k) :
    act k g (includeModes k a) = includeModes k (act k g a) :=
  (natural k g (Cup.includeModes k) a).symm

theorem act_coeff (g : GLtwo k) (x : Cochains k) :
    coeff k (act k g x) = act k g (coeff k x) := natural k g (Cup.coeff k) x

theorem act_d (g : GLtwo k) (x : Cochains k) :
    d k (act k g x) = act k g (d k x) := natural k g (Cup.d k) x

theorem act_origin (g : GLtwo k) (a : Modes k) :
    origin k (act k g a) = act k g (origin k a) :=
  natural k g (TrivSqZeroExt.fstHom k k k).toLinearMap a

theorem act_eval (g : GLtwo k) (x : Cochains k) :
    evaluate k (act k g x) = act k g (evaluate k x) := by
  rw [evaluate, LinearMap.comp_apply, act_coeff, act_origin]
  rfl

end
end GLC1.ProjectiveLine.MatCup
