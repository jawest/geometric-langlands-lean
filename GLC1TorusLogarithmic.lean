import GLC1TorusDifferentials

/-!
# A logarithmic connection on the punctured affine line

On the free rank-one module over k[X, X⁻¹], use the connection form
dX/X in the standard frame. Multiplication by X intertwines this
connection with d. Thus X⁻¹ gives a horizontal frame on D(X).
-/

set_option warningAsError true

open GLCAffineOperator Polynomial KaehlerDifferential

namespace GLC1.Torus.PuncturedLine

noncomputable section

variable {k : Type*} [Field k]

local notation "x₀" => algebraMap k[X] (AwayX k) (X : k[X])
local notation "u₀" => IsLocalization.Away.invSelf (S := AwayX k) (X : k[X])

variable (k) in
/-- The rank-one connection ∇s = ds + s · X⁻¹ dX. -/
def logConnection : AwayX k →ₗ[k] Ω[AwayX k⁄k] :=
  (D k (AwayX k)).toLinearMap +
    (LinearMap.toSpanSingleton (AwayX k) _ (u₀ • D k (AwayX k) x₀)).restrictScalars k

theorem logConnection_apply (s : AwayX k) :
    logConnection k s = D k (AwayX k) s + s • (u₀ • D k (AwayX k) x₀) := rfl

theorem logConnection_leibniz (f s : AwayX k) :
    logConnection k (f * s) = f • logConnection k s + s • D k (AwayX k) f := by
  rw [logConnection_apply, logConnection_apply, Derivation.leibniz, smul_add,
    ← smul_smul, add_right_comm]

/-- Multiplication by X identifies ∇ with the trivial connection. -/
theorem D_X_mul (s : AwayX k) :
    D k (AwayX k) (x₀ * s) = x₀ • logConnection k s := by
  rw [Derivation.leibniz, logConnection_apply, smul_add, smul_comm x₀ s, smul_smul x₀ u₀,
    IsLocalization.Away.mul_invSelf, one_smul]

theorem logConnection_zero_iff (s : AwayX k) :
    logConnection k s = 0 ↔ D k (AwayX k) (x₀ * s) = 0 := by
  rw [D_X_mul]
  have h := IsLocalization.Away.algebraMap_isUnit (S := AwayX k) (X : k[X])
  simpa only [smul_zero] using
    (h.smul_left_cancel (x := logConnection k s) (y := 0)).symm

variable (k) in
theorem logConnection_invX : logConnection k u₀ = 0 := by
  rw [logConnection_zero_iff, IsLocalization.Away.mul_invSelf, Derivation.map_one_eq_zero]

/-- Only the zero constant is horizontal in the standard frame. -/
theorem logConnection_constant_iff (c : k) :
    logConnection k (algebraMap k (AwayX k) c) = 0 ↔ c = 0 := by
  rw [logConnection_zero_iff, D_eq_zero_iff, Derivation.leibniz,
    Derivation.map_algebraMap, derivAwayX_apply_X, smul_zero, zero_add, smul_eq_mul, mul_one]
  constructor
  · intro h
    have he := congrArg (evalAt (1 : k) one_ne_zero) h
    simpa using he
  · rintro rfl
    exact map_zero _

variable [CharZero k]

/-- The horizontal sections are precisely the scalar multiples of X⁻¹. -/
theorem logHorizontal_iff (s : AwayX k) :
    logConnection k s = 0 ↔ ∃ c : k, s = c • u₀ := by
  rw [logConnection_zero_iff, D_zero_iff_constant]
  apply exists_congr
  intro c
  rw [Algebra.smul_def, ← (IsLocalization.Away.algebraMap_isUnit
    (S := AwayX k) (X : k[X])).mul_right_inj (b := s), mul_left_comm x₀,
    IsLocalization.Away.mul_invSelf, mul_one]

variable (k) in
theorem ker_logConnection :
    LinearMap.ker (logConnection k) = Submodule.span k {u₀} := by
  ext s
  rw [LinearMap.mem_ker, logHorizontal_iff, Submodule.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

/-- Evaluation at a nonzero point a. The section taking value b at a is (ab)/X. -/
def logHorizontalEval (a : k) (ha : a ≠ 0) : LinearMap.ker (logConnection k) ≃ₗ[k] k where
  toFun s := evalAt a ha s.val
  invFun b := ⟨(a * b) • u₀, (logHorizontal_iff _).mpr ⟨a * b, rfl⟩⟩
  map_add' s t := map_add (evalAt a ha) s.val t.val
  map_smul' c s := map_smul (evalAt a ha) c s.val
  left_inv s := by
    apply Subtype.ext
    obtain ⟨c, hc⟩ := (logHorizontal_iff s.val).mp s.property
    change (a * evalAt a ha s.val) • u₀ = s.val
    rw [hc, map_smul, evalAt_invX, smul_eq_mul, mul_left_comm, mul_inv_cancel₀ ha, mul_one]
  right_inv b := by
    change evalAt a ha ((a * b) • u₀) = b
    rw [map_smul, evalAt_invX, smul_eq_mul, mul_comm a b, mul_assoc, mul_inv_cancel₀ ha, mul_one]

theorem logHorizontalEval_apply (a : k) (ha : a ≠ 0) (s : LinearMap.ker (logConnection k)) :
    logHorizontalEval a ha s = evalAt a ha s.val := rfl

theorem logHorizontalEval_symm (a : k) (ha : a ≠ 0) (b : k) :
    ((logHorizontalEval a ha).symm b).val = (a * b) • u₀ := rfl

end

end GLC1.Torus.PuncturedLine
