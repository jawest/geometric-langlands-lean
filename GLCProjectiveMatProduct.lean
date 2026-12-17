import GLCProjectiveCupCycles
import GLCProjectiveCupGrading
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Notation

/-! Full 2 by 2 matrices. Matrix multiplication on cochains uses the ordered cup in each summand. The constant and residue matrices use ordinary matrix multiplication over the square-zero algebra. -/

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

abbrev Mat (A : Type*) := Matrix (Fin 2) (Fin 2) A
abbrev Cochains := Mat C
abbrev Modes := Mat H

def star (x y : Cochains k) : Cochains k :=
  Matrix.of fun i j => Cup.cup k (x i 0) (y 0 j) + Cup.cup k (x i 1) (y 1 j)

theorem entry (x y : Cochains k) (i j : Fin 2) :
    star k x y i j = Cup.cup k (x i 0) (y 0 j) + Cup.cup k (x i 1) (y 1 j) := rfl

theorem assoc (x y z : Cochains k) :
    star k (star k x y) z = star k x (star k y z) := by
  apply Matrix.ext
  intro i j
  simp only [entry, map_add, LinearMap.add_apply, Cup.associative]
  abel

def product : Cochains k →ₗ[k] Cochains k →ₗ[k] Cochains k where
  toFun x := {
    toFun := star k x
    map_add' := by
      intro y z
      apply Matrix.ext
      intro i j
      simp only [entry, Matrix.add_apply, map_add]
      abel
    map_smul' := by
      intro a y
      apply Matrix.ext
      intro i j
      simp only [entry, Matrix.smul_apply, map_smul, RingHom.id_apply, smul_add] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply Matrix.ext
    intro i j
    change star k (x+y) z i j = (star k x z + star k y z) i j
    simp only [entry, Matrix.add_apply, map_add, LinearMap.add_apply]
    abel
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro y
    apply Matrix.ext
    intro i j
    change star k (a • x) y i j = (a • star k x y) i j
    simp only [entry, Matrix.smul_apply, map_smul, LinearMap.smul_apply, smul_add]

def d : Cochains k →ₗ[k] Cochains k := (Cup.d k).mapMatrix
def includeModes : Modes k →ₗ[k] Cochains k := (Cup.includeModes k).mapMatrix
def coeff : Cochains k →ₗ[k] Modes k := (Cup.coeff k).mapMatrix
def parity (x : Cochains k) : Cochains k := x.map (Cup.parity k)

theorem d_entry (x : Cochains k) (i j : Fin 2) : d k x i j = Cup.d k (x i j) := rfl
theorem inc_entry (a : Modes k) (i j : Fin 2) :
    includeModes k a i j = Cup.includeModes k (a i j) := rfl
theorem coeff_entry (x : Cochains k) (i j : Fin 2) :
    coeff k x i j = Cup.coeff k (x i j) := rfl

theorem d_squared (x : Cochains k) : d k (d k x) = 0 :=
  Matrix.ext fun i j => Cup.d_squared k (x i j)

theorem closed (a : Modes k) : d k (includeModes k a) = 0 :=
  Matrix.ext fun i j => Cup.closed k (a i j)

theorem coeff_d (x : Cochains k) : coeff k (d k x) = 0 :=
  Matrix.ext fun i j => Cup.coeff_d k (x i j)

theorem coeff_include (a : Modes k) : coeff k (includeModes k a) = a :=
  Matrix.ext fun i j => Cup.coeff_include k (a i j)

theorem include_mul (a b : Modes k) :
    includeModes k (a*b) = star k (includeModes k a) (includeModes k b) := by
  apply Matrix.ext
  intro i j
  simp only [inc_entry, Matrix.mul_apply, Fin.sum_univ_two, map_add, Cup.include_mul, entry]

theorem leibniz (x y : Cochains k) :
    d k (star k x y) = star k (d k x) y + star k (parity k x) (d k y) := by
  apply Matrix.ext
  intro i j
  simp only [d_entry, entry, map_add, Cup.leibniz, Matrix.add_apply, parity, Matrix.map_apply]
  abel

end
end GLC1.ProjectiveLine.MatCup
