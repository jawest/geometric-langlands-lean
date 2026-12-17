import GLCProjectiveCartierAffine
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Both homotopies live in modules over the downstairs coordinate rings.
Use restriction of scalars along coefficient-preserving substitution. -/

open Polynomial KaehlerDifferential
open LaurentPolynomial (T invert)
namespace GLC1.ProjectiveLine.Cartier
noncomputable section
universe u
open TwoChart Forms DeRham Cech Sections
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k
section
variable {k} {R : Type u} [CommRing R] [Algebra k R] (φ : R →ₐ[k] R)

def pushed : ModuleCat.{u} R := (ModuleCat.restrictScalars φ.toRingHom).obj (ModuleCat.of R R)

def over (f : R →ₗ[k] R) (h : ∀ a x, f (x * φ a) = f x * φ a) :
    pushed φ →ₗ[R] pushed φ where
  toFun x := f x
  map_add' x y := map_add f _ _
  map_smul' a x := by
    exact (congrArg f (mul_comm (φ a) (show R from x))).trans ((h a _).trans (mul_comm (f x) (φ a)))

private def intoPush (f : R →ₗ[k] R) (h : ∀ a x, f (x * a) = f x * φ a) :
    R →ₗ[R] pushed φ where
  toFun x := f x
  map_add' x y := map_add f _ _
  map_smul' a x := by
    exact (congrArg f (mul_comm _ _)).trans ((h a _).trans (mul_comm (f x) (φ a)))

private def fromPush (f : R →ₗ[k] R) (h : ∀ a x, f (x * φ a) = f x * a) :
    pushed φ →ₗ[R] R where
  toFun x := f x
  map_add' x y := map_add f _ _
  map_smul' a x := by
    exact (congrArg f (mul_comm (φ a) (show R from x))).trans ((h a _).trans (mul_comm _ _))

private def pushSplit {d : R →ₗ[k] R} (s : Split d R)
    (hd : ∀ a x, d (x * φ a) = d x * φ a)
    (hi : ∀ a x, s.i₀ (x * a) = s.i₀ x * φ a)
    (hj : ∀ a x, s.i₁ (x * a) = s.i₁ x * φ a)
    (hc : ∀ a x, s.c₀ (x * φ a) = s.c₀ x * a)
    (he : ∀ a x, s.c₁ (x * φ a) = s.c₁ x * a)
    (hh : ∀ a x, s.h (x * φ a) = s.h x * φ a) : Split (over φ d hd) R where
  i₀ := intoPush φ s.i₀ hi
  i₁ := intoPush φ s.i₁ hj
  c₀ := fromPush φ s.c₀ hc
  c₁ := fromPush φ s.c₁ he
  h := over φ s.h hh
  closed := s.closed
  kills := s.kills
  left₀ := s.left₀
  left₁ := s.left₁
  hom₀ := s.hom₀
  hom₁ := s.hom₁

end
variable (i : Side.{u}) (p : ℕ) [NeZero p] [CharP k p]

def laurentPush : Split (over (stretch k p) (euler k) (euler_mul k p)) L₀ :=
  pushSplit _ (logSplit k p) _ (fun a x => map_mul (stretch k p) x a)
    (fun a x => map_mul (stretch k p) x a) (select_mul k p) (select_mul k p) (primitive_mul k p)

omit [NeZero p] in
theorem affineD_mul (a f : k[X]) :
    affineD k i (f * expand k p a) = affineD k i f * expand k p a := by
  apply mul_left_injective₀ (X_ne_zero (R := k))
  dsimp only
  apply chart_injective k i
  rw [affine_square, map_mul, expand_chart, euler_mul, ← affine_square, mul_right_comm,
    map_mul _ _ (expand k p a), expand_chart]

omit [CharP k p] in
theorem extract_mul (a f : k[X]) :
    extract k p (f * expand k p a) = extract k p f * a := by
  apply chart_injective k Side.zero
  rw [extract_chart, map_mul, expand_chart, select_mul, ← extract_chart, map_mul]

omit [CharP k p] in
theorem direct_mul (a f : k[X]) :
    directForm k p (f * expand k p a) = directForm k p f * a := by
  apply mul_left_injective₀ (X_ne_zero (R := k))
  dsimp only
  rw [directForm_X, mul_right_comm, extract_mul, ← directForm_X, mul_right_comm]

omit [NeZero p] in
theorem integrate_mul (a f : k[X]) :
    integrate k i (f * expand k p a) = integrate k i f * expand k p a := by
  apply chart_injective k i
  rw [integrate_chart, mul_right_comm, map_mul, expand_chart, primitive_mul, ← integrate_chart,
    map_mul, expand_chart]

def affinePush : Split (over (expand k p) (affineD k i) (affineD_mul k i p)) k[X] :=
  pushSplit _ (affineSplit k i p) _ (fun a x => map_mul (expand k p) x a)
    (fun a x => by
      change expand k p (x * a) * X ^ (p - 1) = expand k p x * X ^ (p - 1) * expand k p a
      rw [map_mul, mul_right_comm]) (extract_mul k p) (direct_mul k p) (integrate_mul k i p)

theorem affinePush_one (x : pushed (expand k p)) (n : ℕ) :
    ((affinePush k i p).one (Submodule.Quotient.mk x)).coeff n =
      (show k[X] from x).coeff ((n + 1) * p - 1) :=
  directForm_coeff k p x n

end
end GLC1.ProjectiveLine.Cartier
