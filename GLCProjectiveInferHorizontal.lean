import GLCProjectiveAFrameGlobal
import GLCProjectiveKLineRealize

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Infer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

open KUniversal AFrame
local notation "A" => DualNumber k[X]
local notation "T" => Spec (CommRingCat.of A)
local notation "V" => Spec (CommRingCat.of k[X])
local notation "ι₀" => fiber k

variable (i : Side.{u})
local notation "D₁" => relative (RegularDR.chartDer k i)
local notation "D₀" => RegularDR.chartDer k i

theorem scalar_drop (U : (T).Opens) (a : Γ(T,U)) :
    reduceOn U (scalarD D₁ U a) = scalarD D₀ (ι₀ ⁻¹ᵁ U) (reduceOn U a) := by
  have N (m : A) : reduceOn U (scalarD D₁ U (poly k U m)) =
      scalarD D₀ (ι₀ ⁻¹ᵁ U) (reduceOn U (poly k U m)) := by
    rw [drop_poly, show scalarD D₁ U (poly k U m) = poly k U (D₁ m) from scalar_num _ _ _,
      drop_poly]
    exact (scalar_num D₀ _ m.fst).symm
  obtain ⟨s,b,hs,hb⟩ := fraction k U a
  have e := N b
  rw [← hb, scalar_mul, map_add, map_mul, map_mul, N, map_mul, scalar_mul] at e
  exact (hs.map (reduceOn U)).mul_left_cancel (add_right_cancel e)

/-- In either lifted frame the reduced operator is the ordinary signed
chart differential. This includes arbitrary regular sections on subopens. -/
theorem horizontal (x : Line k .geometric false) (U : (T).Opens) (s : Sec (dualChartLine k) U) :
    reduceOn U (extract U ((chartOp x i).app U s)) =
      scalarD D₀ (ι₀ ⁻¹ᵁ U) (reduceOn U (extract U s)) := by
  have z : reduceOn U (poly k U (coeff x i)) = 0 := by
    rw [drop_poly]
    change GLCAffineCartier.Forms.poly _ (side i (0 : k[X] × k[X])) = 0
    rw [map_zero,map_zero]
  have e : extract U ((RegularDR.affine D₁).app U s) = scalarD D₁ U (extract U s) := by
    change _ = extract U ((RegularDR.affine D₁).app U ((extract U).symm (extract U s)))
    rw [LinearEquiv.symm_apply_apply]
  change reduceOn U (extract U ((RegularDR.affine D₁).app U s + poly k U (coeff x i) • s)) = _
  rw [map_add, map_smul, smul_eq_mul, map_add, map_mul, z, zero_mul, add_zero, e, scalar_drop]

end
end GLC1.ProjectiveLine.Infer
