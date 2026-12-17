import GLCProjectiveEffectiveDirect
import GLCProjectiveEffectiveMaps
import GLCProjectiveEffectiveGlobal
import GLCProjectiveEffectiveGauge

/-! Gauges give actual morphisms of both matching module sheaves, natural for their additive connections. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "D" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "A" => Spec (CommRingCat.of D)
local notation "W" => Spec (CommRingCat.of B)
local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))
local notation "Z" => space k
local notation "ι" i => chart k i
local notation "M" => ModuleCat.of D D
local notation "N" => ModuleCat.of B B

variable {k} {b : Bool} {x y z : Line k .geometric b} (f : x ⟶ y)

def components (i : Side.{u}) : arm k i ⟶ arm k i :=
  (push (ι i)).map (scale (factor f i))

def overlapMap : tip k ⟶ tip k := (push (common k)).map (scale (commonFactor f))

theorem aligned (s t : Weights k)
    (h : ∀ i, (t i).val * res k i (factor f i) = commonFactor f * (s i).val) :
    CompatibleMap (boundary k s) (boundary k t) (components f) (overlapMap f) :=
  aligned_push (chart k) (fun i => (j i)) (common k) (route k)
    (fun i => edge (res k i) (s i)) (fun i => edge (res k i) (t i))
    (fun i => scale (factor f i)) (scale (commonFactor f))
    (fun i => scale_square (res k i) (s i) (t i) (factor f i) (commonFactor f) (h i))

def onLine : sectionsLine x ⟶ sectionsLine y :=
  liftMap (aligned f (lineUnit x) (lineUnit y) (line_square f))

def onForms : sectionsForms x ⟶ sectionsForms y :=
  liftMap (aligned f (formUnit x) (formUnit y) (form_square f))

theorem map_chart (i : Side.{u}) :
    onLine f ≫ proj k (lineUnit y) i = proj k (lineUnit x) i ≫ components f i :=
  lift_pr (aligned f (lineUnit x) (lineUnit y) (line_square f)) i

theorem exchange : Exchanges (components f) (pieces x) (pieces y) :=
  direct_exchange (chart k) (fun i => scale (factor f i)) (chartOp x) (chartOp y) (factor_all f)

theorem naturality :
    nabla x ≫ forgetMap (onForms f) = forgetMap (onLine f) ≫ nabla y :=
  natural (horizontal x) (horizontal y)
    (aligned f (lineUnit x) (lineUnit y) (line_square f))
    (aligned f (formUnit x) (formUnit y) (form_square f))
    (exchange f)

theorem components_id (x : Line k .geometric b) (i : Side.{u}) : components (𝟙 x) i = 𝟙 _ := by
  rw [components, factor_id, scale_one, CategoryTheory.Functor.map_id]
  rfl

theorem components_comp (g : y ⟶ z) (i : Side.{u}) :
    components (f ≫ g) i = components f i ≫ components g i := by
  rw [components, factor_comp, scale_mul, Functor.map_comp]
  rfl

def realization (k : Type u) [Field k] (b : Bool) : Line k .geometric b ⥤ (space k).Modules where
  obj := sectionsLine
  map := onLine
  map_id a := lift_id (aligned (𝟙 a) _ _ (line_square (𝟙 a))) (components_id a)
  map_comp f g := lift_comp (aligned f _ _ (line_square f)) (aligned g _ _ (line_square g))
    (aligned (f ≫ g) _ _ (line_square (f ≫ g))) (components_comp f g)

end
end GLC1.ProjectiveLine.Effective
