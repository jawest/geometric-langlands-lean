import GLCProjectiveEffectiveSpace
import GLCProjectiveEffectiveLocal

/-! The line transition acts on the zero side. Overlap coefficients of the form target are in dX and in the infinity line frame, so the infinity branch acquires X⁻². -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "D" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "A" => Spec (CommRingCat.of D)
local notation "W" => Spec (CommRingCat.of B)
local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))
local notation "Z" => space k
local notation "ι" i => chart k i
local notation "M" => ModuleCat.of D D
local notation "N" => ModuleCat.of B B

variable {k}

def side (i : Side.{u}) : P →+* k[X] :=
  match i with
  | .zero => RingHom.fst _ _
  | .infinity => RingHom.snd _ _

def part (i : Side.{u}) : DualNumber P →+* D := dual (side i)

def diagonalPair (a : D) : DualNumber P := ((a.fst,a.fst),(a.snd,a.snd))

theorem part_diag (i : Side.{u}) (a : D) : part i (diagonalPair a) = a := by
  cases i <;> rfl

def jacUnit (k : Type u) [Field k] : Bˣ :=
  Units.map (TrivSqZeroExt.inlHom L L).toMonoidHom
    (LaurentPolynomial.isUnit_T (-2)).unit

theorem jac_val : (jacUnit k).val = jac k := rfl

variable {b : Bool} (x : Line k .geometric b)

def lineUnit : Side.{u} → Bˣ
  | .zero => transition k x.data
  | .infinity => 1

def formUnit : Side.{u} → Bˣ
  | .zero => transition k x.data
  | .infinity => jacUnit k

def coeff (i : Side.{u}) : D := part i (forms k x.data)
def targetCoeff : B := rightForm k (forms k x.data)

theorem formula (i : Side.{u}) (a : D) :
    (formUnit x i).val * res k i (connection (RegularDR.chartDer k i) (coeff x i) a) =
      connection (Cup.deriv k) (targetCoeff x) ((lineUnit x i).val * res k i a) := by
  cases i
  · have h : Compatible k x.data := x.valid
    refine Eq.trans ?_ (h (res k Side.zero a)).symm
    exact congrArg ((transition k x.data).val * ·)
      (zero_res k (forms k x.data) (diagonalPair a))
  · change (jacUnit k).val * _ = connection _ _ (1 * res k Side.infinity a)
    rw [one_mul, jac_val]
    exact (right_jac k (connection (Cup.grad k) (forms k x.data) (diagonalPair a))).symm.trans
      (infinity_res k (forms k x.data) (diagonalPair a))

def chartOp (i : Side.{u}) := localOp (relative (RegularDR.chartDer k i)) (coeff x i)
def commonOp := localOp (relative (Cup.deriv k)) (targetCoeff x)

end
end GLC1.ProjectiveLine.Effective
