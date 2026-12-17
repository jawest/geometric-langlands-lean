import GLCProjectiveEffectivePairs
import GLCProjectiveEffectiveEdge
import GLCProjectiveEffectiveSpace

/-! The two signed matching sheaves will use different overlap units. The same equalizer and projections work for both. -/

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

abbrev Weights := Side.{u} → Bˣ
def arm (i : Side.{u}) := (push (ι i)).obj (tilde M)
def tip := (push (common k)).obj (tilde N)
variable (t : Weights k)

def boundary (i : Side.{u}) : arm k i ⟶ tip k :=
  bring (ι i) (j i) (common k) (route k i) (edge (res k i) (t i))

def glued : (Z).Modules := pairs (boundary k t)

def proj (i : Side.{u}) : glued k t ⟶ arm k i :=
  pr (boundary k t) i

end
end GLC1.ProjectiveLine.Effective
