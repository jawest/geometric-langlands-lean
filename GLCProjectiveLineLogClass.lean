import GLCProjectiveLineDeRhamGroups

/-!
# The two-chart Čech–de Rham class of a twist

Use the transition from infinity to zero, e∞ = g e₀. Its representative
is g⁻¹ dg, with positive residue z for g = X^z. The class lives in the
explicit degree-two quotient of this cover.
-/

open CategoryTheory Opposite Polynomial KaehlerDifferential
open LaurentPolynomial (T)
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLC1.ProjectiveLine.LogClass
noncomputable section
universe u
open TwoChart Twist Cech Forms DeRham

variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k

/-- Read the image of a chart numerator under the actual overlap isomorphism. -/
def entry (z : ℤ) (q : k[X]) : L₀ :=
  overlapCoordinate k
    (((Charts.infinityOverlap k z).inv ≫ (Charts.zeroOverlap k z).hom).val.app (op ⊤)
      (numerator (projection k Side.infinity) q))

theorem entry_eq (z : ℤ) (q : k[X]) :
    entry k z q = chartRing k Side.infinity q * T z := by
  rw [entry, Charts.transition]
  exact change_numerator k z q

theorem entry_one (z : ℤ) : entry k z 1 = T z := by
  rw [entry_eq, map_one, one_mul]

/-- The scalar of the infinity-to-zero transition, evaluated on the generator. -/
def transition (z : ℤ) : (L₀)ˣ where
  val := entry k z 1
  inv := entry k (-z) 1
  val_inv := by rw [entry_one, entry_one, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero]
  inv_val := by rw [entry_one, entry_one, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero]

theorem transition_add (m n : ℤ) : transition k (m + n) = transition k m * transition k n := by
  apply Units.ext
  change entry k (m + n) 1 = entry k m 1 * entry k n 1
  rw [entry_one, entry_one, entry_one, LaurentPolynomial.T_add]

/-- Multiplication on the tensor of the two free overlap lines intertwines
the tensor transition with the transition of the sum twist. -/
theorem tensor_transition (m n : ℤ) :
    (TensorProduct.congr
      (LinearEquiv.smulOfUnit (transition k m) : L₀ ≃ₗ[L₀] L₀)
      (LinearEquiv.smulOfUnit (transition k n) : L₀ ≃ₗ[L₀] L₀)).trans
        (TensorProduct.lid L₀ L₀) =
    (TensorProduct.lid L₀ L₀).trans (LinearEquiv.smulOfUnit (transition k (m + n))) := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨x, rfl⟩ := (TensorProduct.lid L₀ L₀).symm.surjective v
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    TensorProduct.lid_symm_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
    transition_add]
  change ((transition k m).val * 1) * ((transition k n).val * x) =
    ((transition k m).val * (transition k n).val) * x
  rw [mul_one, mul_assoc]

/-- Realize the logarithmic Kähler differential as an overlap form. -/
def logSection (g : (L₀)ˣ) : Intersection k :=
  (overlapCoordinate k).symm (laurentFrame k ((g⁻¹).val • D k L₀ g.val))

theorem logSection_mul (g h : (L₀)ˣ) :
    logSection k (g * h) = logSection k g + logSection k h := by
  have a : ((g * h)⁻¹).val * g.val = (h⁻¹).val := by
    rw [← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have b : ((g * h)⁻¹).val * h.val = (g⁻¹).val := by
    rw [mul_comm g h, ← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  unfold logSection
  rw [Units.val_mul, Derivation.leibniz, smul_add, smul_smul, smul_smul, a, b,
    add_comm, map_add, map_add]

theorem logSection_one : logSection k 1 = 0 := by
  simp [logSection]

theorem logSection_inv (g : (L₀)ˣ) : logSection k g⁻¹ = -logSection k g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← logSection_mul, inv_mul_cancel, logSection_one]

def representative : ℤ →+ Intersection k where
  toFun z := logSection k (transition k z)
  map_zero' := by
    have h : transition k 0 = 1 := Units.ext ((entry_one k 0).trans LaurentPolynomial.T_zero)
    rw [h, logSection_one]
  map_add' m n := by rw [transition_add, logSection_mul]

theorem representative_one : representative k 1 = dlog k := by
  apply (overlapCoordinate k).injective
  apply (laurentFrame k).symm.injective
  rw [dlog_form]
  change (laurentFrame k).symm (overlapCoordinate k ((overlapCoordinate k).symm
    (laurentFrame k (entry k (-1) 1 • D k L₀ (entry k 1 1))))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, entry_one, entry_one]

theorem representative_eq (z : ℤ) : representative k z = (z : k) • dlog k := by
  have h := map_zsmul (representative k) z (1 : ℤ)
  rw [zsmul_eq_mul, mul_one, Int.cast_id, representative_one] at h
  rw [h, Int.cast_smul_eq_zsmul]

def twistClass (z : ℤ) : Second k := Submodule.Quotient.mk (representative k z)

theorem class_residue (z : ℤ) : degreeTwo k (twistClass k z) = (z : k) := by
  change residue k (representative k z) = _
  rw [representative_eq, map_smul, residue_dlog, smul_eq_mul, mul_one]

theorem class_tensor (m n : ℤ) :
    twistClass k (m + n) = twistClass k m + twistClass k n := by
  rw [twistClass, map_add]
  rfl

/-- A change of generator on the full affine chart, restricted to D(X). -/
def chartUnit (i : Side.{u}) (a : k[X]ˣ) : (L₀)ˣ :=
  Units.map (chartRing k i).toMonoidHom a

/-- The local logarithmic forms, in the frames dX and −dY. -/
def chartLog (i : Side.{u}) (a : k[X]ˣ) : k[X] :=
  frame k i ((a⁻¹).val • D k k[X] a.val)

theorem chartLog_restrict (i : Side.{u}) (a : k[X]ˣ) :
    overlapCoordinate k (logSection k (chartUnit k i a)) =
      chartRing k i (chartLog k i a) * jacobian k i := by
  rw [logSection, LinearEquiv.apply_symm_apply, chartLog, ← pullForm_coordinate,
    pullForm_smul, pullForm_D]
  rfl

open Equalizer

def correction (a b : k[X]ˣ) : Pairs k :=
  (polynomial k Side.zero (chartLog k Side.zero a),
    polynomial k Side.infinity (chartLog k Side.infinity b))

theorem correction_difference (a b : k[X]ˣ) :
    sectionDifference k (-2) (correction k a b) =
      logSection k (chartUnit k Side.zero a) - logSection k (chartUnit k Side.infinity b) := by
  apply (overlapCoordinate k).injective
  rw [correction, overlapCoordinate_difference, difference_apply, map_sub,
    chartLog_restrict, chartLog_restrict, jacobian_zero, jacobian_infinity, mul_one]
  rfl

/-- For e₀' = a e₀ and e∞' = b e∞ read the image of b in the new zero frame. -/
def reframed (z : ℤ) (a b : k[X]ˣ) : (L₀)ˣ :=
  (chartUnit k Side.zero a)⁻¹ * (chartUnit k Side.infinity b * transition k z)

theorem reframed_entry (z : ℤ) (a b : k[X]ˣ) :
    (reframed k z a b).val = chartRing k Side.zero (a⁻¹).val * entry k z b.val := by
  rw [entry_eq]
  change _ * (chartRing k Side.infinity b.val * entry k z 1) = _
  rw [entry_one]
  rfl

/-- With zero-minus-infinity Čech difference, the logarithmic representative
changes by minus the total boundary of the two chart logarithms. -/
theorem frame_boundary (z : ℤ) (a b : k[X]ˣ) :
    logSection k (reframed k z a b) =
      representative k z - dOne k (0, correction k a b) := by
  rw [reframed, logSection_mul, logSection_mul, logSection_inv, dOne_apply]
  change _ = logSection k (transition k z) -
    (sectionDifference k (-2) (correction k a b) - overlapD k 0)
  rw [correction_difference, map_zero]
  abel

theorem class_reframed (z : ℤ) (a b : k[X]ˣ) :
    (Submodule.Quotient.mk (logSection k (reframed k z a b)) : Second k) = twistClass k z := by
  rw [frame_boundary, twistClass]
  change (LinearMap.range (dOne k)).mkQ _ = (LinearMap.range (dOne k)).mkQ _
  rw [map_sub, sub_eq_self]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩

end
end GLC1.ProjectiveLine.LogClass
