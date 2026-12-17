import GLCProjectiveCartierDirectMap
import GLCProjectiveCartierDirectPower

/-! On the Laurent intersection use the log frame. The signed chart
frames dX and −dY both restrict by multiplying by the local coordinate.
Thus t = 1 gives functions, and t = X gives one-forms. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient GLCSchemeModulePullback
open GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Direct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open Polynomial TwoChart Forms
variable (k : Type u) [Field k] (p : ℕ)
local notation "L₀" => LaurentPolynomial k
local notation "P" => AlgHom.toRingHom (expand k p)
local notation "Q" => AlgHom.toRingHom (stretch k p)
attribute [local instance] laurent_principal

def ordinary (R : Type u) [CommRing R] : Frame R :=
  ⟨ModuleCat.of R R, tilde (ModuleCat.of R R), Iso.refl _⟩

def image {R : Type u} [CommRing R] [IsPrincipalIdealRing R] (φ : R →+* R) : Frame R :=
  ⟨restricted φ, target φ, directIso φ⟩

def downstairs (t : k[X]) : Data k where
  chart := ordinary k[X]
  common := ordinary L₀
  res i := {
    toFun x := chartRing k i ((show k[X] from x) * t)
    map_add' x y := by
      change chartRing k i (((show k[X] from x) + (show k[X] from y)) * t) = _
      rw [add_mul, map_add]
    map_smul' a x := by
      change chartRing k i (a * (show k[X] from x) * t) =
        chartRing k i a * chartRing k i ((show k[X] from x) * t)
      rw [mul_assoc, map_mul] }

def upstairs (t : k[X]) : Data k where
  chart := image P
  common := image Q
  res i := {
    toFun x := chartRing k i ((show k[X] from x) * t)
    map_add' x y := by
      change chartRing k i (((show k[X] from x) + (show k[X] from y)) * t) = _
      rw [add_mul, map_add]
    map_smul' a x := by
      change chartRing k i (expand k p a * (show k[X] from x) * t) =
        stretch k p (chartRing k i a) * chartRing k i ((show k[X] from x) * t)
      rw [mul_assoc, map_mul, expand_chart] }

/-- This is the actual restriction morphism on sections of the affine
direct images. Its effect on all numerators specifies it uniquely. -/
theorem restriction_num (t : k[X]) (i : Side.{u}) (m : k[X]) :
    ((upstairs k p t).restrict i).val.app (op ⊤) (StructureSheaf.toOpen k[X] ⊤ m) =
      StructureSheaf.toOpen L₀ ⊤ (chartRing k i (m * t)) := by
  let H := upstairs k p t
  have e : H.chart.sectionOf m = StructureSheaf.toOpen k[X] ⊤ m := directIso_num P ⊤ m
  have h : H.common.sectionOf (H.res i m) = StructureSheaf.toOpen L₀ ⊤ (chartRing k i (m * t)) :=
    directIso_num Q ⊤ (chartRing k i (m * t))
  rw [← e, ← h]
  exact Frame.edge_section _ (U := H.chart) (T := H.common) (H.res i) m

variable [CharP k p]

def differential : Data.Arrow (upstairs k p 1) (upstairs k p X) where
  poly i := over (expand k p) (affineD k i) (affineD_mul k i p)
  laurent := over (stretch k p) (euler k) (euler_mul k p)
  compat i f := by
    let x : k[X] := f
    change chartRing k i (affineD k i x * X) = euler k (chartRing k i (x * 1))
    rw [mul_one, affine_square]

theorem differential_chart (i : Side.{u}) :
    (differential k p).localMap i = chartD k p i := rfl

theorem differential_overlap :
    (differential k p).commonMap = overlapD k p := rfl

end
end GLC1.ProjectiveLine.Cartier.Direct
