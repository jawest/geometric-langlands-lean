import GLCProjectiveCartierModes

/-! Inverse Cartier on a polynomial chart sends f dX to
expand(f) X^(p-1) dX. Both infinity frames have a minus sign. -/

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

variable (i : Side.{u})

def affineD : k[X] →ₗ[k] k[X] :=
  ((frame k i).restrictScalars k).toLinearMap.comp (D k k[X]).toLinearMap

theorem chart_injective : Function.Injective (chartRing k i) := by
  cases i
  · exact toLaurent_injective
  · exact invert.injective.comp toLaurent_injective

/-- On either chart multiply by the local coordinate before reading the
signed form as a coefficient of dX/X. Indeed −dY/Y = dX/X. -/
theorem form_log (f : k[X]) :
    logFrame k (chartRing k i f * jacobian k i) = chartRing k i (f * X) := by
  change chartRing k i f * jacobian k i * T 1 = _
  rw [map_mul, mul_assoc]
  cases i
  · rw [jacobian_zero, one_mul]
    exact congrArg (fun t => chartRing k Side.zero f * t) toLaurent_X.symm
  · rw [jacobian_infinity, ← LaurentPolynomial.T_add]
    change _ = _ * invert (toLaurent (X : k[X]))
    rw [toLaurent_X, LaurentPolynomial.invert_T]
    rfl

theorem affine_square (f : k[X]) :
    chartRing k i (affineD k i f * X) = euler k (chartRing k i f) := by
  rw [← form_log]
  change logFrame k (chartRing k i (frame k i (D k k[X] f)) * jacobian k i) =
    logFrame k (laurentFrame k (D k L₀ (chartRing k i f)))
  rw [← pullForm_coordinate, pullForm_D]

def integrate : Side.{u} → k[X] →ₗ[k] k[X]
  | .zero => (divide k).comp (LinearMap.mulRight k X)
  | .infinity => -((divide k).comp (LinearMap.mulRight k X))

theorem integrate_chart (f : k[X]) :
    chartRing k i (integrate k i f) = primitive k (chartRing k i (f * X)) := by
  cases i
  · exact divide_spec k _
  · simp only [integrate, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.mulRight_apply]
    change invert (toLaurent (-divide k (f * X))) = primitive k (invert (toLaurent (f * X)))
    rw [map_neg, map_neg, divide_spec, primitive_invert]

variable (p : ℕ) [NeZero p]

theorem extract_chart (f : k[X]) :
    chartRing k i (extract k p f) = selectP k p (chartRing k i f) := by
  cases i
  · exact extract_spec k p f
  · change invert (toLaurent _) = selectP k p (invert (toLaurent _))
    rw [extract_spec, select_invert]

omit [NeZero p] in
theorem expand_chart (f : k[X]) :
    chartRing k i (expand k p f) = stretch k p (chartRing k i f) := by
  cases i
  · exact (stretch_chart k p f).symm
  · change invert (toLaurent _) = stretch k p (invert (toLaurent _))
    rw [stretch_invert, stretch_chart]

def inverseForm : k[X] →ₗ[k] k[X] :=
  (LinearMap.mulRight k (X ^ (p - 1))).comp (expand k p).toLinearMap

theorem inverseForm_X (f : k[X]) : inverseForm k p f * X = expand k p (f * X) := by
  change expand k p f * X ^ (p - 1) * X = _
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (NeZero.pos p), map_mul, expand_X]

def directForm : k[X] →ₗ[k] k[X] where
  toFun f := (extract k p (f * X)).divX
  map_add' f g := by
    rw [add_mul, map_add]
    ext n
    simp only [coeff_divX, coeff_add]
  map_smul' a f := by
    rw [smul_mul_assoc, map_smul]
    ext n
    simp only [coeff_divX, coeff_smul, RingHom.id_apply]

theorem directForm_X (f : k[X]) : directForm k p f * X = extract k p (f * X) := by
  have h := divX_mul_X_add (extract k p (f * X))
  have e : (extract k p (f * X)).coeff 0 = 0 := by
    change (contract p (f * X)).coeff 0 = 0
    rw [coeff_contract (NeZero.ne p), zero_mul, coeff_mul_X_zero]
  rw [e, C_0, add_zero] at h
  exact h

/-- The usual coefficient formula with no root extraction on k. -/
theorem directForm_coeff (f : k[X]) (n : ℕ) :
    (directForm k p f).coeff n = f.coeff ((n + 1) * p - 1) := by
  change (contract p (f * X)).divX.coeff n = _
  rw [coeff_divX, coeff_contract (NeZero.ne p)]
  have h : 0 < (n + 1) * p := Nat.mul_pos (Nat.succ_pos _) (NeZero.pos p)
  exact (congrArg (fun m => (f * X).coeff m) (Nat.sub_add_cancel h).symm).trans
    (coeff_mul_X _ _)

variable [CharP k p]

private theorem form_injective : Function.Injective (fun x : k[X] => chartRing k i (x * X)) :=
  (chart_injective k i).comp (mul_left_injective₀ X_ne_zero)

def affineSplit : Split (affineD k i) k[X] where
  i₀ := (expand k p).toLinearMap
  i₁ := inverseForm k p
  c₀ := extract k p
  c₁ := directForm k p
  h := integrate k i
  closed f := by
    apply form_injective k i
    dsimp only [AlgHom.toLinearMap_apply]
    rw [affine_square, expand_chart, euler_stretch, zero_mul, map_zero]
  kills f := by
    apply form_injective k i
    dsimp only
    rw [directForm_X, extract_chart, affine_square, select_euler, zero_mul, map_zero]
  left₀ f := by
    apply chart_injective k i
    change chartRing k i (extract k p (expand k p f)) = _
    rw [extract_chart, expand_chart, select_stretch]
  left₁ f := by
    apply form_injective k i
    dsimp only
    rw [directForm_X, inverseForm_X, extract_chart, expand_chart, select_stretch]
  hom₀ f := by
    apply chart_injective k i
    change chartRing k i (expand k p (extract k p f) + _) = _
    rw [map_add, expand_chart, extract_chart, integrate_chart, affine_square]
    exact (logSplit k p).hom₀ _
  hom₁ f := by
    apply form_injective k i
    dsimp only
    rw [add_mul, map_add, inverseForm_X, directForm_X, expand_chart, extract_chart,
      affine_square, integrate_chart]
    exact split_log k p _

end
end GLC1.ProjectiveLine.Cartier
