import GLCProjectiveCotangentUniversal
import GLCAffineCartierBilinear

/-! Local multiplication of signed differential coefficients by sections realizes the symbol on chart subopens. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Cotangent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
variable (k : Type u) [Field k]
local notation "B" => LaurentPolynomial (Base k)
local notation "R" => Base k
local notation "Z" => space (Base k)
local notation "F₀" => glued (form (1 : Bˣ))

open GLCAffineCartier.Forms (PairAt Bilinear IsTensor tensor_of_frames)
open Cohomology
variable {k}
variable {t : (LaurentPolynomial (Base k))ˣ} {w : (Base k)[X] × (Base k)[X]} (h : NilGauge.Compatible t w)

def act {M N : (space (Base k)).Modules} (d : underlying M ⟶ underlying N)
    (U : (Z).Opens) (m : Sec M U) : Sec N U := d.val.app (op U) m

def symbol (U : (Z).Opens) (a : Γ(Z,U)) (m : Sec (glued (line t)) U) :
    Sec (glued (form t)) U :=
  act (nabla k h) U (a • m) - a • act (nabla k h) U m

def readEquiv (i : Side.{u}) (U : (Z).Opens) (hu : U ≤ (chart (Base k) i).opensRange) :
    Sec F₀ U ≃ₗ[Γ(Z,U)] Γ(Z,U) where
  toFun w := (ringChart i U hu).symm (coefficient k i U w)
  invFun a := Equiv.ofBijective _ (read_bijective k i U hu) |>.symm <| ringChart i U hu a
  left_inv w := by
    dsimp only
    rw [RingEquiv.apply_symm_apply]
    exact (Equiv.ofBijective _ (read_bijective k i U hu)).symm_apply_apply w
  right_inv a := by
    dsimp only
    let e := Equiv.ofBijective _ (read_bijective k i U hu)
    change (ringChart i U hu).symm (e (e.symm _)) = _
    rw [e.apply_symm_apply, RingEquiv.symm_apply_apply]
  map_add' w v := by rw [read_add, map_add]
  map_smul' a w := by
    rw [read_smul, map_mul]
    change (ringChart i U hu).symm (ringChart i U hu a) * _ = a * _
    rw [RingEquiv.symm_apply_apply]

theorem local_pair (U : (Z).Opens) (hu : (atlas k).small U) :
    ∃ β : PairAt F₀ (glued (line t)) (glued (form t)) U,
      (∀ a m, β ((signedD k).app U a) m = symbol h U a m) ∧
      ∃ w : Sec F₀ U, Function.Bijective (fun a : Γ(Z,U) => a • w) ∧
        Function.Bijective (β w) := by
  obtain ⟨i, hi⟩ := hu
  let e := readEquiv i U hi
  let L (t : Weights (Base k)) : Sec (glued t) U ≃ₗ[Γ(Z,U)] Sec (arm R i) U :=
    LinearEquiv.ofBijective ((proj t i).val.app (op U)).hom <|
      Effective.bij (chart (Base k)) (opening R) (common R) (route R) (Cubic.square R)
        (toCommon t) i U hi
  let v := (L (line t)).trans (L (form t)).symm
  let β : PairAt F₀ (glued (line t)) (glued (form t)) U :=
    (LinearMap.toSpanSingleton _ _ v.toLinearMap).comp e.toLinearMap
  refine ⟨β, ?_, e.symm 1, ?_, ?_⟩
  · intro a m
    have hd : (chart (Base k) i).app U (e ((signedD k).app U a)) =
        Effective.scalarD (Cubic.δ k i) (chart (Base k) i ⁻¹ᵁ U) ((chart (Base k) i).app U a) :=
      ((ringChart i U hi).apply_symm_apply _).trans (read_d k i U a)
    apply (L (form t)).injective
    change L (form t) (e ((signedD k).app U a) • v m) =
      L (form t) (_ - a • _)
    rw [map_smul, map_sub, map_smul, show L (form t) (v m) = L (line t) m from
      (L (form t)).apply_symm_apply _]
    apply eq_sub_iff_add_eq.mpr
    have r := Cubic.leibniz k h i U a m
    rw [← hd] at r
    exact r.symm
  · have h : (fun a : Γ(Z,U) => a • e.symm 1) = ⇑e.symm := by
      funext a
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [h]
    exact e.symm.bijective
  · have h : β (e.symm 1) = v.toLinearMap := by
      change e (e.symm 1) • v.toLinearMap = _
      rw [e.apply_symm_apply, one_smul]
    rw [h]
    exact v.bijective

end
end GLC1.ProjectiveLine.Cotangent
