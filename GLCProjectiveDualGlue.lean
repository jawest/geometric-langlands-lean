import GLCProjectiveDualPairs
import GLCProjectiveDualBoundary
import GLCProjectiveDualOperator

/-! The signed target is isomorphic to the module sheaf of matching chart Kähler forms with the ELine transition. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.DualForms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KaehlerDifferential
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))
local notation "M" => ModuleCat.of A (Ω[A⁄K])
local notation "N" => ModuleCat.of B (Ω[B⁄K])
local notation "O₀" => ModuleCat.of A A
local notation "O₁" => ModuleCat.of B B
local notation "V" => Spec (CommRingCat.of A)
local notation "W" => Spec (CommRingCat.of B)

open Cartier.Direct

def chartPush (i : Side.{u}) := (push (chart k i)).obj (tilde M)
def commonPush := (push (common k)).obj (tilde N)

def chartChange (i : Side.{u}) : arm k i ≅ chartPush k i :=
  (push (chart k i)).mapIso (chartIsoK k i)

def commonChange : tip k ≅ commonPush k :=
  (push (common k)).mapIso (commonIsoK k)

variable {k} {b : Bool} (x : Line k .geometric b)

def kBoundary (i : Side.{u}) : chartPush k i ⟶ commonPush k :=
  bring (chart k i) (j i) (common k) (route k i) (kEdge x i)

theorem edge_square (i : Side.{u}) :
    (chartIsoK k i).hom ≫ kEdge x i =
      edge (res k i) (formUnit x i) ≫ (push (j i)).map (commonIsoK k).hom :=
  transfer_square («M» := M) («N» := N) (res k i) (formUnit x i) (chartFrame k i) (overlapFrame k)

theorem commutes (i : Side.{u}) :
    (chartChange k i).hom ≫ kBoundary x i =
      boundary k (formUnit x) i ≫ (commonChange k).hom :=
  bring_natural (chart k i) (j i) (common k) (route k i)
    (edge (res k i) (formUnit x i)) (kEdge x i) (chartIsoK k i).hom (commonIsoK k).hom
    (edge_square x i)

def target : (space k).Modules := pairs (kBoundary x)

def comparison : sectionsForms x ≅ target x :=
  pairsIso (boundary k (formUnit x)) (kBoundary x) (chartChange k) (commonChange k)
    (commutes x)

theorem comparison_pr (i : Side.{u}) :
    (comparison x).hom ≫ pr (kBoundary x) i =
      proj k (formUnit x) i ≫ (chartChange k i).hom :=
  forward_pr (boundary k (formUnit x)) (kBoundary x) (chartChange k) (commonChange k) (commutes x) i

end
end GLC1.ProjectiveLine.DualForms
