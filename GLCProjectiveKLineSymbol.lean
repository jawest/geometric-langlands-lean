import GLCProjectiveKUnivGlobal
import GLCAffineCartierBilinear

/-! Read the signed differential on a chart subopen, including the sign
at infinity. Its coefficient times a line section gives the symbol. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineCartier.Forms
namespace GLC1.ProjectiveLine.KLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KUniversal Cohomology
variable {k : Type u} [Field k]
local notation "Z" => space k
local notation "S₀" => sectionsForms (base k)
variable {b : Bool} (x : Line k .geometric b)

def act {M N : (space k).Modules} (d : underlying M ⟶ underlying N)
    (U : (Z).Opens) (m : Sec M U) : Sec N U := d.val.app (op U) m

def symbol (U : (Z).Opens) (a : Γ(Z,U)) (m : Sec (sectionsLine x) U) :
    Sec (sectionsForms x) U :=
  act (nabla x) U (a • m) - a • act (nabla x) U m

def readEquiv (i : Side.{u}) (U : (Z).Opens) (hu : U ≤ (chart k i).opensRange) :
    Sec S₀ U ≃ₗ[Γ(Z,U)] Γ(Z,U) where
  toFun w := (ringChart i U hu).symm (read k i U w)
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

theorem local_pair (U : (Z).Opens) (hu : (KUniversal.atlas k).small U) :
    ∃ B : PairAt S₀ (sectionsLine x) (sectionsForms x) U,
      (∀ a m, B ((signedD k).app U a) m = symbol x U a m) ∧
      ∃ w : Sec S₀ U, Function.Bijective (fun a : Γ(Z,U) => a • w) ∧
        Function.Bijective (B w) := by
  obtain ⟨i, hi⟩ := hu
  let e := readEquiv i U hi
  let L (t : Weights k) : Sec (glued k t) U ≃ₗ[Γ(Z,U)] Sec (arm k i) U :=
    LinearEquiv.ofBijective ((proj k t i).val.app (op U)).hom <|
      Effective.bij (chart k) (opening k) (common k) (route k) (Effective.square k)
        (toCommon k t) i U hi
  let v := (L (lineUnit x)).trans (L (formUnit x)).symm
  let B : PairAt S₀ (sectionsLine x) (sectionsForms x) U :=
    (LinearMap.toSpanSingleton _ _ v.toLinearMap).comp e.toLinearMap
  refine ⟨B, ?_, e.symm 1, ?_, ?_⟩
  · intro a m
    have h : (chart k i).app U (e ((signedD k).app U a)) =
        scalarD (relative (RegularDR.chartDer k i)) (chart k i ⁻¹ᵁ U) ((chart k i).app U a) :=
      ((ringChart i U hi).apply_symm_apply _).trans (read_d k i U a)
    apply (L (formUnit x)).injective
    change L (formUnit x) (e ((signedD k).app U a) • v m) =
      L (formUnit x) (_ - a • _)
    rw [map_smul, map_sub, map_smul, show L (formUnit x) (v m) = L (lineUnit x) m from
      (L (formUnit x)).apply_symm_apply _]
    apply eq_sub_iff_add_eq.mpr
    have r := nabla_rule x i U a m
    rw [← h] at r
    exact r.symm
  · have h : (fun a : Γ(Z,U) => a • e.symm 1) = ⇑e.symm := by
      funext a
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [h]
    exact e.symm.bijective
  · have h : B (e.symm 1) = v.toLinearMap := by
      change e (e.symm 1) • v.toLinearMap = _
      rw [e.apply_symm_apply, one_smul]
    rw [h]
    exact v.bijective

end
end GLC1.ProjectiveLine.KLine
