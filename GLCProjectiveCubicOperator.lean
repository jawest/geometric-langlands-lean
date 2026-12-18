import GLCProjectiveCubicSpace

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cubic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart NilGauge Weight Cartier.Direct
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]

/-! Use dX, −dY and dlog X respectively. The base-field derivations
below are restrictions of R-derivations and hence kill all thickened scalars. -/
open Cohomology
variable (k : Type u) [Field k] [Algebra k R]
variable {t : (LaurentPolynomial R)ˣ} {w : R[X] × R[X]}

def line (t : (LaurentPolynomial R)ˣ) : Weights R
  | .zero => 1
  | .infinity => t

def form (t : (LaurentPolynomial R)ˣ) : Weights R
  | .zero => twist R 1
  | .infinity => t * twist R (-1)

def potential (w : R[X] × R[X]) : Side.{u} → R[X]
  | .zero => w.1
  | .infinity => w.2

def δ : Side.{u} → Derivation k R[X] R[X]
  | .zero => derivative'.restrictScalars k
  | .infinity => -((derivative' (R := R)).restrictScalars k)

def θ : Derivation k (LaurentPolynomial R) (LaurentPolynomial R) :=
  (NilGauge.relative R).restrictScalars k

def logCoeff (w : R[X] × R[X]) := left R w * T 1

theorem formula (h : Compatible t w) (i : Side.{u}) (a : R[X]) :
    (form t i).val * res R i (δ k i a + potential w i * a) =
      θ k ((line t i).val * res R i a) + logCoeff w * ((line t i).val * res R i a) := by
  cases i
  · change T 1 * (derivative a + w.1 * a).toLaurent =
      euler R (1 * a.toLaurent) + (w.1.toLaurent * T 1) * (1 * a.toLaurent)
    have d : euler R a.toLaurent = (derivative a).toLaurent * T 1 := euler_left R (a,0)
    rw [one_mul,d,map_add,map_mul]
    ring
  · let f := res R Side.infinity
    change t.val * T (-1) * f (-derivative a + w.2 * a) =
      relative R (t.val * f a) + logCoeff w * (t.val * f a)
    have d : relative R (f a) = f (-derivative a) * T (-1) := euler_right R (0,a)
    rw [mul_comm (logCoeff w),logCoeff,h (f a),d,map_add,map_mul f]
    change _ = t.val * (f (-derivative a) * T (-1) + f a * (f w.2 * T (-1)))
    ring

local notation "B" => LaurentPolynomial R
local notation "A" => Spec (CommRingCat.of R[X])
local notation "W" => Spec (CommRingCat.of (LaurentPolynomial R))
local notation "M" => ModuleCat.of R[X] R[X]
local notation "N" => ModuleCat.of (LaurentPolynomial R) (LaurentPolynomial R)
local notation "j" i => Spec.map (CommRingCat.ofHom (res R i))

def chartOp (w : R[X] × R[X]) (i : Side.{u}) : SectionOp (tilde M) :=
  Effective.localOp (δ k i) (potential w i)
def commonOp (w : R[X] × R[X]) : SectionOp (tilde N) :=
  Effective.localOp (θ k) (logCoeff w)

def pieces (w : R[X] × R[X]) (i : Side.{u}) : SectionOp (arm R i) :=
  (chartOp k w i).direct (chart R i)
def middle (w : R[X] × R[X]) : SectionOp (tip R) := (commonOp k w).direct (common R)

theorem covariance (h : Compatible t w) : Effective.Covariant
    (boundary (line t)) (boundary (form t)) (pieces k w) (middle k w) :=
  Effective.transfer (chart R) (fun i => (j i)) (common R) (route R)
    (fun i => Effective.edge (res R i) (line t i)) (fun i => Effective.edge (res R i) (form t i))
    (chartOp k w) (commonOp k w) (fun i => Effective.affineSquare (δ k i) (θ k)
      (potential w i) (logCoeff w) (res R i) (line t i) (form t i) (formula k h i))

def nabla (h : Compatible t w) :
    underlying (glued (line t)) ⟶ underlying (glued (form t)) :=
  Effective.additive _ _ _ _ (covariance k h)

theorem leibniz (h : Compatible t w) : Effective.Rule (chart R) (δ k) (potential w)
    (boundary (line t)) (boundary (form t)) (middle k w) (covariance k h) :=
  Effective.rule (chart R) (δ k) (potential w) _ _ _ (covariance k h)

end
end GLC1.ProjectiveLine.Cubic
