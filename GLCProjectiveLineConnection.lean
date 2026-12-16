import GLCProjectiveLineLogClass

/-!
# Regular connections on a twist in the two affine charts

Take ∇s = ds + sω on each chart. The change of section coordinates
from infinity to zero is multiplication by g = X^z. Intertwining for
all Laurent sections forces g⁻¹ dg = ω∞ − ω₀ on the overlap.
-/

open Polynomial KaehlerDifferential
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLC1.ProjectiveLine.Connection
noncomputable section
universe u
open TwoChart Forms LogClass DeRham Cech Equalizer Sections

variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k
local notation "P₀" => Ω[k[X]⁄k]

section
variable {A : Type u} [CommRing A] [Algebra k A]

/-- Connection in a chosen generator of the free rank-one module. -/
def nabla (ω : Ω[A⁄k]) : A →ₗ[k] Ω[A⁄k] :=
  (D k A).toLinearMap + (LinearMap.toSpanSingleton A _ ω).restrictScalars k

theorem nabla_apply (ω : Ω[A⁄k]) (s : A) :
    nabla k ω s = D k A s + s • ω := rfl

theorem leibniz (ω : Ω[A⁄k]) (f s : A) :
    nabla k ω (f * s) = f • nabla k ω s + s • D k A f := by
  rw [nabla_apply, nabla_apply, Derivation.leibniz, smul_add, ← smul_smul, add_right_comm]

/-- Every regular rank-one connection in this frame has this form. -/
theorem determined_by_one (F : A →ₗ[k] Ω[A⁄k])
    (h : ∀ f s, F (f * s) = f • F s + s • D k A f) : F = nabla k (F 1) := by
  apply LinearMap.ext
  intro s
  simpa only [mul_one, one_smul, add_comm, nabla_apply] using h s 1

private theorem intertwine_iff (g : Aˣ) (a b : Ω[A⁄k]) :
    (∀ s : A, nabla k a (g.val * s) = g.val • nabla k b s) ↔
      (g⁻¹).val • D k A g.val = b - a := by
  constructor
  · intro h
    have e := h 1
    rw [mul_one, nabla_apply, nabla_apply, Derivation.map_one_eq_zero, zero_add, one_smul] at e
    have t := congrArg (fun x : Ω[A⁄k] => (g⁻¹).val • x) e
    dsimp only at t
    rw [smul_add, smul_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, one_smul] at t
    exact eq_sub_iff_add_eq.mpr t
  · intro h s
    have e : nabla k a g.val = g.val • b := by
      have t := congrArg (fun x : Ω[A⁄k] => g.val • x) (eq_sub_iff_add_eq.mp h)
      dsimp only at t
      rw [smul_add, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul] at t
      exact t
    rw [mul_comm, leibniz, e, nabla_apply, smul_add, smul_comm s g.val, add_comm]

end

/-- Extension of the chart operator to the overlap agrees with the Kähler
pullback on every chart section. -/
theorem restrict_nabla (i : Side.{u}) (a : P₀) (p : k[X]) :
    Forms.read k i (restrictForm k i (nabla k a p)) =
      nabla k (pullForm k (chartRing k i) a) (chartRing k i p) := by
  rw [read_restrictForm, nabla_apply, map_add, pullForm_D, pullForm_smul, nabla_apply]

/-- Intertwining by the actual transition on the entire Laurent overlap. -/
def Compatible (z : ℤ) (a b : P₀) : Prop :=
  ∀ s : L₀, nabla k (pullForm k (chartRing k Side.zero) a) ((transition k z).val * s) =
    (transition k z).val • nabla k (pullForm k (chartRing k Side.infinity) b) s

/-- Chart forms expressed in the signed frames dX, −dY. -/
def chartPair (a b : P₀) : Pairs k :=
  (polynomial k Side.zero (frame k Side.zero a),
    polynomial k Side.infinity (frame k Side.infinity b))

def asSection : Ω[L₀⁄k] ≃ₗ[k] Intersection k :=
  ((laurentFrame k).restrictScalars k).trans (overlapCoordinate k).symm

theorem difference_pair (a b : P₀) :
    sectionDifference k (-2) (chartPair k a b) =
      asSection k (pullForm k (chartRing k Side.zero) a -
        pullForm k (chartRing k Side.infinity) b) := by
  apply (overlapCoordinate k).injective
  rw [chartPair, overlapCoordinate_difference, difference_apply]
  change _ = overlapCoordinate k ((overlapCoordinate k).symm (laurentFrame k _))
  rw [LinearEquiv.apply_symm_apply, map_sub, pullForm_coordinate, pullForm_coordinate,
    jacobian_zero, jacobian_infinity, mul_one]
  rfl

/-- Čech difference is zero minus infinity, hence the minus on the pair. -/
theorem compatible_iff_boundary (z : ℤ) (a b : P₀) :
    Compatible k z a b ↔ representative k z = sectionDifference k (-2) (-chartPair k a b) := by
  rw [Compatible, intertwine_iff, map_neg, difference_pair, ← map_neg, neg_sub]
  exact ((asSection k).injective.eq_iff).symm

/-- The obstruction is the previously computed degree-two logarithmic class. -/
theorem class_zero {z : ℤ} {a b : P₀} (h : Compatible k z a b) :
    twistClass k z = 0 := by
  rw [twistClass, Submodule.Quotient.mk_eq_zero, range_dOne]
  exact ⟨_, ((compatible_iff_boundary k z a b).mp h).symm⟩

theorem degree_zero {z : ℤ} {a b : P₀} (h : Compatible k z a b) : (z : k) = 0 := by
  rw [← class_residue, class_zero k h, map_zero]

/-- If the degree is zero in the field, the plain derivatives in the two
charts intertwine on every Laurent section. -/
theorem zero_forms (z : ℤ) (hz : (z : k) = 0) : Compatible k z 0 0 := by
  rw [compatible_iff_boundary, representative_eq, hz, zero_smul, map_neg,
    difference_pair, map_zero, map_zero, sub_zero, map_zero, neg_zero]

/-- The injectivity of the form difference also gives uniqueness in the
fixed chart generators. -/
theorem forms_zero {z : ℤ} {a b : P₀} (h : Compatible k z a b) : a = 0 ∧ b = 0 := by
  have e := (compatible_iff_boundary k z a b).mp h
  have t := (compatible_iff_boundary k z 0 0).mp (zero_forms k z (degree_zero k h))
  have he := neg_injective (forms_injective k (e.symm.trans t))
  have h₀ := congrArg (fun s : Pairs k => coordinate k Side.zero s.1) he
  have h₁ := congrArg (fun s : Pairs k => coordinate k Side.infinity s.2) he
  dsimp only [chartPair] at h₀ h₁
  rw [coordinate_polynomial, coordinate_polynomial] at h₀ h₁
  exact ⟨(frame k Side.zero).injective h₀, (frame k Side.infinity).injective h₁⟩

theorem exists_iff (z : ℤ) : (∃ a b : P₀, Compatible k z a b) ↔ (z : k) = 0 := by
  constructor
  · rintro ⟨a, b, h⟩
    exact degree_zero k h
  · exact fun h => ⟨0, 0, zero_forms k z h⟩

theorem exists_iff_dvd (p : ℕ) [CharP k p] (z : ℤ) :
    (∃ a b : P₀, Compatible k z a b) ↔ (p : ℤ) ∣ z :=
  (exists_iff k z).trans (CharP.intCast_eq_zero_iff k p z)

theorem exists_iff_charZero [CharZero k] (z : ℤ) :
    (∃ a b : P₀, Compatible k z a b) ↔ z = 0 := by
  rw [exists_iff, Int.cast_eq_zero]

/-- A matching section differentiates to a matching pair with the extra
transition X⁻² of the differential line. -/
theorem maps_matching {z : ℤ} {a b : P₀} (h : Compatible k z a b)
    {p q : k[X]} (hp : (p, q) ∈ matching k z) :
    (frame k Side.zero (nabla k a p), frame k Side.infinity (nabla k b q)) ∈
      matching k (z - 2) := by
  have hg : (transition k z).val = LaurentPolynomial.T z := entry_one k z
  have he : (transition k z).val * chartRing k Side.infinity q = chartRing k Side.zero p := by
    rw [hg, mul_comm]
    exact ((mem_matching p q).mp hp).symm
  have hm := h (chartRing k Side.infinity q)
  rw [he, ← restrict_nabla, ← restrict_nabla, read_restrictForm, read_restrictForm] at hm
  have hc := congrArg (laurentFrame k) hm
  rw [map_smul, pullForm_coordinate, pullForm_coordinate, jacobian_zero, jacobian_infinity,
    mul_one, smul_eq_mul, hg, mul_left_comm] at hc
  rw [mem_matching, LaurentPolynomial.T_sub]
  exact hc

/-- The induced k-linear operator on actual global sections, via the
two matching equivalences. This is a statement on this cover. -/
def onGlobal {z : ℤ} {a b : P₀} (h : Compatible k z a b) :
    Global k z →ₗ[k] Global k (z - 2) :=
  let localOp (i : Side.{u}) (ω : P₀) :=
    ((frame k i).restrictScalars k).toLinearMap.comp (nabla k ω)
  let f := (localOp Side.zero a).prodMap (localOp Side.infinity b)
  let r := f.comp (matching k z).subtype
  let m := r.codRestrict (matching k (z - 2)) (fun s => maps_matching k h s.property)
  (globalLinearEquiv k (z - 2)).symm.toLinearMap.comp
    (m.comp (globalLinearEquiv k z).toLinearMap)

theorem onGlobal_pair {z : ℤ} {a b : P₀} (h : Compatible k z a b) (s : Global k z) :
    (globalLinearEquiv k (z - 2) (onGlobal k h s)).val =
      (frame k Side.zero (nabla k a (globalLinearEquiv k z s).val.1),
       frame k Side.infinity (nabla k b (globalLinearEquiv k z s).val.2)) := by
  unfold onGlobal
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

end
end GLC1.ProjectiveLine.Connection
