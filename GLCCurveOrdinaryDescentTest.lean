import GLCCurveDescentEquivalence
import GLCCurveDescentFunctor
import GLCCurveOverlapHorizontal
import GLCCurvePairwiseConnection
import Mathlib.RingTheory.Kaehler.Polynomial

/-! Nonconstant gauge and round-trip tests on D(X) and D(1−X). -/

namespace GLCCurveOrdinaryDescentTest

section
open GLCCurvePairwise GLCCurvePrincipalAdapter Polynomial TensorProduct
open GLCAmitsurCoaction (counit counit_tmul)
namespace PairwiseSmoke
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 90000
local notation "A" => ℚ[X]

section Twist
variable {ι : Type} (R : ι → Type) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  (v : ∀ i, (R i)ˣ)

def turn (i j : ι) : R i ⊗[A] R j ≃ₗ[A] R j ⊗[A] R i :=
  (TensorProduct.comm A (R i) (R j)).trans <|
    TensorProduct.congr
      ((LinearEquiv.smulOfUnit ((v j)⁻¹) : R j ≃ₗ[R j] R j).restrictScalars A)
      ((LinearEquiv.smulOfUnit (v i) : R i ≃ₗ[R i] R i).restrictScalars A)

theorem turn_tmul (i j : ι) (x : R i) (y : R j) :
    turn R v i j (x ⊗ₜ[A] y) =
      ((↑(v j)⁻¹ : R j) * y) ⊗ₜ[A] ((v i : R i) * x) := rfl

def twisted : Transitions A R R where
  map := turn R v
  left i j b t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul x y =>
      rw [TensorProduct.smul_tmul', turn_tmul, turn_tmul, smul_eq_mul]
      change _ = _ ⊗ₜ[A] (b * ((v i : R i) * x))
      rw [mul_left_comm (v i : R i) b x]
      rfl
  right i j c t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul x y =>
      change turn R v i j (x ⊗ₜ[A] (c * y)) = _
      rw [turn_tmul, turn_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_left_comm _ c y]
  diagonal i t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [turn_tmul, counit_tmul, counit_tmul, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm,
        Units.inv_mul, one_mul, mul_comm]
  cocycle i j k t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul y z =>
        simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, turn_tmul,
          TensorProduct.leftComm_tmul, Units.inv_mul_cancel_left]

variable [Finite ι]

theorem orientation (p : Pack R) :
    (datum A R R (twisted R v)).rho p =
      (fun j => (↑(v j)⁻¹ : R j) * p j) ⊗ₜ[A] (fun i => (v i : R i)) := by
  apply pair_ext
  intro j i
  rw [rho_pair]
  change turn R v i j ((1 : R i) ⊗ₜ[A] p j) = _
  rw [turn_tmul, mul_one]
  rfl

end Twist
def opens : Set A := {X, 1-X}
instance opensFinite : Finite opens := (show Set.Finite opens by simp [opens]).to_subtype
theorem cover : Ideal.span opens = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hx : X ∈ Ideal.span opens := Ideal.subset_span (by simp [opens])
  have hy : 1 - X ∈ Ideal.span opens := Ideal.subset_span (by simp [opens])
  simpa using (Ideal.span opens).add_mem hy hx

abbrev charts (r : opens) := Localization.Away r.val

def unitOn (r : opens) : (charts r)ˣ :=
  (IsLocalization.map_units (charts r)
    (⟨r.val, Submonoid.mem_powers _⟩ : Submonoid.powers r.val)).unit

def sectionV : Pack charts := fun i => unitOn i

theorem signed :
    (datum A charts charts (twisted charts unitOn)).rho sectionV =
      (1 : Pack charts) ⊗ₜ[A] sectionV ∧
    (1 : Pack charts) ⊗ₜ[A] sectionV ≠ sectionV ⊗ₜ[A] (1 : Pack charts) := by
  constructor
  · rw [orientation]
    have hv : (fun j => (↑(unitOn j)⁻¹ : charts j) * sectionV j) = (1 : Pack charts) :=
      funext fun j => Units.inv_mul (unitOn j)
    rw [hv]
    rfl
  · intro h
    letI := product_faithful charts cover
    obtain ⟨a,ha,_⟩ := (GLCAmitsur.equalizer A (Sections charts) sectionV).mp h
    have read (r : opens) (hr : r.val ≠ 0) : a = r.val :=
      IsLocalization.injective (charts r)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hr) (congrFun ha r)
    have hy : (1 - X : A) ≠ 0 := by
      intro hy'
      have := congrArg (evalRingHom (0 : ℚ)) hy'
      simp at this
    have he : (X : A) = 1-X :=
      (read ⟨X, by simp [opens]⟩ X_ne_zero).symm.trans (read ⟨1-X, by simp [opens]⟩ hy)
    have := congrArg (evalRingHom (0 : ℚ)) he
    simp at this

def glued : GLCAmitsurCoaction.invariants A (Sections charts) (Pack charts)
    (datum A charts charts (twisted charts unitOn)) := ⟨sectionV, signed.1⟩

theorem recovered (i : opens) :
    chart charts charts (twisted charts unitOn) i (1 ⊗ₜ[A] glued) =
      algebraMap A (charts i) i.val := by
  rw [chart_tmul, one_smul]
  rfl

end
end PairwiseSmoke
end

section
open GLCCurvePairwise GLCCurveConnectionGlue PairwiseSmoke Polynomial TensorProduct KaehlerDifferential
namespace TwistTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000
local notation "A" => ℚ[X]

section Line
variable {B : Type} [CommRing B] [Algebra ℚ B] (v : Bˣ)

def gauge : B →+ (Ω[B⁄ℚ] ⊗[B] B) where
  toFun x := D ℚ B (↑v⁻¹ * x) ⊗ₜ[B] (v : B)
  map_zero' := by simp
  map_add' x y := by rw [mul_add, map_add, add_tmul]

theorem gauge_rule : Leibniz ℚ B B (gauge v) := by
  intro a x
  change D ℚ B (↑v⁻¹ * (a * x)) ⊗ₜ[B] (v : B) =
    a • (D ℚ B (↑v⁻¹ * x) ⊗ₜ[B] (v : B)) + _
  rw [mul_left_comm, Derivation.leibniz, add_tmul, ← TensorProduct.smul_tmul',
    TensorProduct.smul_tmul, smul_eq_mul, mul_comm _ (v : B), Units.mul_inv_cancel_left]

variable [Algebra A B] [IsScalarTower ℚ A B] [Algebra.FormallyEtale A B]

theorem converted (x : B) : inBase ℚ A B B (gauge v) (↑v * x) =
    (LinearMap.mul A B (v : B)).lTensor (Ω[A⁄ℚ]) (ringD ℚ A B x) := by
  change baseForms ℚ A B B (D ℚ B (↑v⁻¹ * (↑v * x)) ⊗ₜ[B] (v : B)) =
    (LinearMap.mul A B (v : B)).lTensor (Ω[A⁄ℚ])
      (baseForms ℚ A B B (D ℚ B x ⊗ₜ[B] (1 : B)))
  rw [Units.inv_mul_cancel_left]
  obtain ⟨t, ht⟩ := (tensorKaehlerEquivOfFormallyEtale ℚ A B).surjective (D ℚ B x)
  rw [← ht]
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t s ht hs => rw [map_add, add_tmul, add_tmul, map_add, map_add, map_add, ht, hs]
  | tmul b ω =>
    rw [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, TensorProduct.smul_tmul,
      TensorProduct.smul_tmul, baseForms_map, baseForms_map, LinearMap.lTensor_tmul,
      LinearMap.mul_apply', smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

end Line

attribute [local instance] GLCCurvePairwise.etaleChart
local notation "U" => charts
local notation "V" => unitOn
local notation "W" => Ω[A⁄ℚ]
local notation "J" => twisted U V
local notation "F" => (fun i => gauge (V i))
local notation "HF" => (fun i => gauge_rule (V i))

theorem horizontal : HorizontalTransitions U U J F HF := by
  intro i j t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul x z =>
    obtain ⟨y, rfl⟩ : ∃ y : U j, (V j : U j) * y = z :=
      ⟨↑(V j)⁻¹ * z, Units.mul_inv_cancel_left _ _⟩
    let g := (turn U V i j).toLinearMap.lTensor W
    change twice U U F HF j i (turn U V i j (x ⊗ₜ[A] ((V j : U j) * y))) =
      g (twice U U F HF i j (x ⊗ₜ[A] ((V j : U j) * y)))
    rw [turn_tmul, Units.inv_mul_cancel_left, twice, twice, tensorConnection_tmul,
      tensorConnection_tmul, converted, converted, map_add, add_comm]
    congr 1
    · generalize ringD ℚ A (U i) x = b
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b c hb hc => simp only [map_add, add_tmul, tmul_add, hb, hc]
      | tmul w u =>
        simp only [g, LinearMap.lTensor_tmul, LinearMap.mul_apply', TensorProduct.assoc_tmul,
          TensorProduct.leftComm_tmul, LinearEquiv.coe_coe, turn_tmul, Units.inv_mul_cancel_left]
    · generalize ringD ℚ A (U j) y = b
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b c hb hc => simp only [map_add, add_tmul, tmul_add, hb, hc]
      | tmul w u =>
        simp only [g, LinearMap.lTensor_tmul, LinearMap.mul_apply', TensorProduct.assoc_tmul,
          TensorProduct.leftComm_tmul, LinearEquiv.coe_coe, turn_tmul, Units.inv_mul_cancel_left]

def first : opens := ⟨X, by simp [opens]⟩

theorem nonzero : gauge (V first) (1 : U first) ≠ 0 := by
  intro h
  have hv : gauge (V first) (V first : U first) = 0 := by
    change D ℚ (U first) (↑(V first)⁻¹ * (V first : U first)) ⊗ₜ[U first] _ = _
    rw [Units.inv_mul, Derivation.map_one_eq_zero, zero_tmul]
  have e := gauge_rule (V first) (V first : U first) (1 : U first)
  rw [smul_eq_mul, mul_one, hv, h, smul_zero, zero_add] at e
  change 0 = D ℚ (U first) (algebraMap A (U first) X) ⊗ₜ[U first] (1 : U first) at e
  rw [← map_D ℚ ℚ A (U first)] at e
  have he := congrArg (baseForms ℚ A (U first) (U first)) e
  rw [map_zero, baseForms_map] at he
  have ht := congrArg ((TensorProduct.lid A (U first)).toLinearMap.comp
    ((polynomialEquiv ℚ).toLinearMap.rTensor (U first))) he
  rw [map_zero, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, polynomialEquiv_D, derivative_X, TensorProduct.lid_tmul, one_smul] at ht
  have hi := IsLocalization.injective (U first)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (show first.val ≠ 0 from X_ne_zero))
  exact zero_ne_one (hi (by rw [map_zero, map_one]; exact ht))

theorem descended :
    ∃! C, Leibniz ℚ A (GLCAmitsurCoaction.invariants A (Pack U) (Pack U) (datum A U U J)) C ∧
      ∀ i, Restricts C (chart U U J i) (gauge (V i)) :=
  GLCCurvePairwise.effective_horizontal U U J F HF cover horizontal

end
end TwistTest
end

section
open GLCCurveDescent GLCCurveConnectionGlue PairwiseSmoke TwistTest Polynomial TensorProduct
namespace Roundtrip
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

def bundle : Charts ℚ charts where
  M := charts
  T := twisted charts unitOn
  op i := gauge (unitOn i)
  rule i := gauge_rule (unitOn i)
  hor := horizontal

theorem tensor_neg (i j : opens) (t : charts i ⊗[ℚ[X]] charts j) :
    ((-LinearMap.id : charts j →ₗ[charts j] charts j).restrictScalars ℚ[X]).lTensor
      (charts i) t = -t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, neg_add]
  | tmul b p => exact TensorProduct.tmul_neg _ _

def sign : Family bundle bundle where
  lin _ := -LinearMap.id
  hor i := by
    intro x
    change bundle.op i (-x) = _
    rw [map_neg]
    generalize bundle.op i x = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [neg_add, ha, hb, map_add]
    | tmul a b => exact (TensorProduct.tmul_neg _ _).symm
  square i j x := by
    erw [tensor_neg i j, tensor_neg j i, map_neg]

theorem sign_roundtrip :
    (fullyFaithful ℚ charts cover).preimage ((descend ℚ charts cover).map sign) = sign :=
  (fullyFaithful ℚ charts cover).preimage_map sign

theorem sign_moves_generator : onTuples sign glued ≠ (glued : Fixed bundle) := by
  intro h
  have e := congrArg (fun m : Fixed bundle => m.val first) h
  change -(algebraMap ℚ[X] (charts first) X) = algebraMap ℚ[X] (charts first) X at e
  rw [← map_neg] at e
  have he := IsLocalization.injective (charts first)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (show first.val ≠ 0 from X_ne_zero)) e
  have hx := congrArg (evalRingHom (1 : ℚ)) he
  norm_num at hx

end
end Roundtrip
end

section
open GLCCurveDescent CategoryTheory PairwiseSmoke
namespace Roundtrip
set_option warningAsError true

/-- Use both functors and the actual unit, on the nonidentity twisted sign arrow. -/
theorem roundtrip :
    let e := equivalence ℚ charts cover
    e.unitIso.hom.app bundle ≫ e.inverse.map (e.functor.map sign) ≫
      e.unitIso.inv.app bundle = sign := by
  let e := equivalence ℚ charts cover
  have h := e.unitIso.hom.naturality (show bundle ⟶ bundle from sign)
  change (show bundle ⟶ bundle from sign) ≫ e.unitIso.hom.app bundle =
    e.unitIso.hom.app bundle ≫ e.inverse.map (e.functor.map sign) at h
  change e.unitIso.hom.app bundle ≫ e.inverse.map (e.functor.map sign) ≫
    e.unitIso.inv.app bundle = sign
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id (show bundle ⟶ bundle from sign)

end Roundtrip
end

end GLCCurveOrdinaryDescentTest
