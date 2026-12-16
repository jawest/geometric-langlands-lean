import GLCAffineCartierOneForms
import GLCAffineCartierPatchMaps

/-!
# A relative derivation on the glued scheme

Relative means that local constants from the ground field are killed,
tested via the actual chart ring maps on opens inside their image.
-/

open CategoryTheory Opposite AlgebraicGeometry Polynomial GLCAffineOperator
open GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine.TwoChart (model Side chartMap chartMap_cover)
namespace GLCAffineCartier.Forms
open Regular Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "Z" => model k
local notation "A" => line k
local notation "W" => Spec (CommRingCat.of (AwayX k))
local notation "H" => intersection k
local notation "a₀" => pullUnitIso (zeroMap k)
local notation "a₁" => pullUnitIso (infinityMap k)
local notation "L" => scalarAction (scalar k p)
local notation "E" => scalarAction (laurent k p)

def atlas : Patches Z where
  small U := ∃ s : Side.{u}, U ≤ (chartMap k s).opensRange
  down h hu := hu.imp fun _ e => h.trans e
  cover z := by
    obtain ⟨s, y, hy⟩ := chartMap_cover k z
    exact ⟨(chartMap k s).opensRange, ⟨y, hy⟩, s, le_rfl⟩

structure Relative (N : (model k).Modules) where
  app : ∀ U : (Z).Opens, Γ(Z, U) →+ Sec N U
  res : ∀ {U V : (Z).Opens} (i : V ⟶ U) x,
    app V ((Z).presheaf.map i.op x) = N.val.map i.op (app U x)
  mul : ∀ U x y, app U (x * y) = y • app U x + x • app U y
  constant : ∀ (s : Side.{u}) (U : (Z).Opens), U ≤ (chartMap k s).opensRange →
    ∀ x c, (chartMap k s).app U x = poly (chartMap k s ⁻¹ᵁ U) (C c) → app U x = 0

def changeFrame := scaleIso (functions W) (factor k) (factor_unit k)

def omega : (Z).Modules := glue H (a₀ ≪≫ changeFrame k) a₁

def projection (s : Side.{u}) : omega k ⟶ (push (chartMap k s)).obj (functions A) := by
  cases s
  · exact left H (a₀ ≪≫ changeFrame k) a₁
  · exact right H (a₀ ≪≫ changeFrame k) a₁

theorem projection_bijective (s : Side.{u}) (U : (Z).Opens)
    (hu : U ≤ (chartMap k s).opensRange) :
    Function.Bijective ((projection k s).val.app (op U)) := by
  cases s
  · exact left_bijective H (a₀ ≪≫ changeFrame k) a₁ U hu
  · exact right_bijective H (a₀ ≪≫ changeFrame k) a₁ U hu

private theorem first_covariant :
    Horizontal L ((E).direct (zeroMap k)) ((schemeAdj (zeroMap k)).homEquiv _ _ (a₀).hom) := by
  rw [show (schemeAdj (zeroMap k)).homEquiv _ _ (a₀).hom = toPushUnit (zeroMap k) from
    pullUnitIso_transpose _]
  intro U x
  rw [toPushUnit_app, toPushUnit_app]
  exact zero_rule k p U x

private theorem second_covariant :
    Horizontal L (((E).scale (factor k)).direct (infinityMap k))
      ((schemeAdj (infinityMap k)).homEquiv _ _ (a₁).hom) := by
  rw [show (schemeAdj (infinityMap k)).homEquiv _ _ (a₁).hom = toPushUnit (infinityMap k) from
    pullUnitIso_transpose _]
  intro U x
  rw [toPushUnit_app, toPushUnit_app]
  exact infinity_rule k p U x

def pair : Matched H a₀ a₁ (changeFrame k) L L :=
  Classical.choice (matched H a₀ a₁ (changeFrame k) L L E ((E).scale (factor k))
    (first_covariant k p) (second_covariant k p)
    (fun U x => scaleIso_app _ _ _ U ((E).app U x)))

def differential := combine H (changeFrame k) (pair k p)

theorem coefficient (s : Side.{u}) (U : (Z).Opens) (x : Γ(Z, U)) :
    (projection k s).val.app (op U) ((differential k p).app U x) =
      derive (scalar k p) (chartMap k s ⁻¹ᵁ U) ((chartMap k s).app U x) := by
  cases s
  · exact combine_first H (changeFrame k) (pair k p) U x
  · exact combine_second H (changeFrame k) (pair k p) U x

def read (s : Side.{u}) (U : (Z).Opens) (x : Sec (omega k) U) :
    Γ(A, chartMap k s ⁻¹ᵁ U) := (projection k s).val.app (op U) x

theorem read_add (s : Side.{u}) (U : (Z).Opens) (x y : Sec (omega k) U) :
    read k s U (x + y) = read k s U x + read k s U y :=
  ((projection k s).val.app (op U)).hom.map_add x y

theorem read_smul (s : Side.{u}) (U : (Z).Opens) (a : Γ(Z, U)) (x : Sec (omega k) U) :
    read k s U (a • x) = (chartMap k s).app U a * read k s U x :=
  ((projection k s).val.app (op U)).hom.map_smul a x

theorem read_d (s : Side.{u}) (U : (Z).Opens) (x : Γ(Z, U)) :
    read k s U ((differential k p).app U x) =
      derive (scalar k p) (chartMap k s ⁻¹ᵁ U) ((chartMap k s).app U x) :=
  coefficient k p s U x

def universalD : Relative k (omega k) where
  app := (differential k p).app
  res := (differential k p).res
  mul U x y := by
    have h (s : Side.{u}) :
        read k s U ((differential k p).app U (x * y)) =
          read k s U (y • (differential k p).app U x + x • (differential k p).app U y) := by
      rw [read_add, read_smul, read_smul, read_d, read_d, read_d, map_mul, derive_mul,
        mul_comm _ ((chartMap k s).app U y)]
    exact Descent.section_ext H (a₀ ≪≫ changeFrame k) a₁ U (h Side.zero) (h Side.infinity)
  constant s U hu x c hc := by
    apply (projection_bijective k s U hu).1
    rw [map_zero]
    change read k s U ((differential k p).app U x) = 0
    rw [read_d, hc]
    exact derive_constant (p := p) (chartMap k s ⁻¹ᵁ U) c

end
end GLCAffineCartier.Forms
