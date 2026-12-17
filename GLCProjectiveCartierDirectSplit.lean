import GLCProjectiveCartierDirectData

/-! A chain retraction on the pullback sheaves. The differential acts on
the actual power-map direct images on the charts, in the signed frames.
No identification of the pullback with a global derived image is used. -/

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
variable [CharP k p] [NeZero p]

def includeZero : Data.Arrow (downstairs k 1) (upstairs k p 1) where
  poly i := (affinePush k i p).i₀
  laurent := (laurentPush k p).i₀
  compat i f := by
    let x : k[X] := f
    change chartRing k i (expand k p x * 1) = stretch k p (chartRing k i (x * 1))
    rw [mul_one, mul_one, expand_chart]

def includeOne : Data.Arrow (downstairs k X) (upstairs k p X) where
  poly i := (affinePush k i p).i₁
  laurent := (laurentPush k p).i₁
  compat i f := by
    let x : k[X] := f
    change chartRing k i (inverseForm k p x * X) = stretch k p (chartRing k i (x * X))
    rw [inverseForm_X, expand_chart]

def projectZero : Data.Arrow (upstairs k p 1) (downstairs k 1) where
  poly i := (affinePush k i p).c₀
  laurent := (laurentPush k p).c₀
  compat i f := by
    let x : k[X] := f
    change chartRing k i (extract k p x * 1) = selectP k p (chartRing k i (x * 1))
    rw [mul_one, mul_one, extract_chart]

def projectOne : Data.Arrow (upstairs k p X) (downstairs k X) where
  poly i := (affinePush k i p).c₁
  laurent := (laurentPush k p).c₁
  compat i f := by
    let x : k[X] := f
    change chartRing k i (directForm k p x * X) = selectP k p (chartRing k i (x * X))
    rw [directForm_X, extract_chart]

def homotopy : Data.Arrow (upstairs k p X) (upstairs k p 1) where
  poly i := (affinePush k i p).h
  laurent := (laurentPush k p).h
  compat i f := by
    let x : k[X] := f
    change chartRing k i (integrate k i x * 1) = primitive k (chartRing k i (x * X))
    rw [mul_one, integrate_chart]

theorem kernel_chart (i : Side.{u}) :
    (includeZero k p).localMap i = inclusion P (affinePush k i p) := by
  change (𝟙 _) ≫ inclusion P (affinePush k i p) = _
  rw [Category.id_comp]

theorem cokernel_chart (i : Side.{u}) :
    (projectOne k p).localMap i = cartier P (affinePush k i p) := by
  change (directIso P).inv ≫ associated (V := ↥(restricted P)) (affinePush k i p).c₁ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

local notation "d" => Data.Arrow.globalMap (differential k p)
local notation "h" => Data.Arrow.globalMap (homotopy k p)
local notation "i₀" => Data.Arrow.globalMap (includeZero k p)
local notation "i₁" => Data.Arrow.globalMap (includeOne k p)
local notation "c₀" => Data.Arrow.globalMap (projectZero k p)
local notation "c₁" => Data.Arrow.globalMap (projectOne k p)

theorem closed : i₀ ≫ d = 0 :=
  Data.Arrow.comp_zero _ _ (fun i => (affinePush k i p).closed)

theorem kills : d ≫ c₁ = 0 :=
  Data.Arrow.comp_zero _ _ (fun i => (affinePush k i p).kills)

theorem retract_zero : i₀ ≫ c₀ = 𝟙 _ :=
  Data.Arrow.comp_id _ _ (fun i => (affinePush k i p).left₀)

theorem retract_one : i₁ ≫ c₁ = 𝟙 _ :=
  Data.Arrow.comp_id _ _ (fun i => (affinePush k i p).left₁)

theorem homotopy_zero : c₀ ≫ i₀ + d ≫ h = 𝟙 _ :=
  Data.Arrow.sum_id _ _ _ _ (fun i => (affinePush k i p).hom₀)

theorem homotopy_one : c₁ ≫ i₁ + h ≫ d = 𝟙 _ :=
  Data.Arrow.sum_id _ _ _ _ (fun i => (affinePush k i p).hom₁)

end
end GLC1.ProjectiveLine.Cartier.Direct
