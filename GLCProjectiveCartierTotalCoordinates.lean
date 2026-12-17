import GLCProjectiveCartierTotalPower
import GLCProjectiveCartierTotalFrames

/-! Linear coordinates on the ordinary direct images using the identified inverse-image opens. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 240000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

open Direct
open scoped Cech
variable (p : ℕ) [NeZero p]
variable {t : k[X]} {z : ℤ}
local notation "T" => Data.glued (downstairs k t)
variable (e : (downstairs k t).glued ≅ Equalizer.sheaf k z)

def readPair : C₀ k (Global.term k p t) ≃ₗ[k] DeRham.Pairs k :=
  let f : C₀ k T ≃ₗ[k] C₀ k (Equalizer.sheaf k z) :=
    { __ := faces e.hom
      invFun := faces e.inv
      left_inv x := congrArg (fun l => faces l x) e.hom_inv_id
      right_inv x := congrArg (fun l => faces l x) e.inv_hom_id }
  ((fixedFaces k p T).trans f).trans (pairIso k z)

def readEdge : C₁ k (Global.term k p t) ≃ₗ[k] Cech.Intersection k :=
  let f : C₁ k T ≃ₗ[k] C₁ k (Equalizer.sheaf k z) :=
    { __ := edge e.hom
      invFun := edge e.inv
      left_inv x := congrArg (fun l => edge l x) e.hom_inv_id
      right_inv x := congrArg (fun l => edge l x) e.inv_hom_id }
  ((fixedEdge k p T).trans f).trans (overlapIso k z)

theorem read_square (x : C₀ k (Global.term k p t)) :
    readEdge k p e (δ _ x) = Cech.sectionDifference k z (readPair k p e x) := by
  change overlapIso k z (edge e.hom (fixedEdge k p T (δ _ x))) =
    Cech.sectionDifference k z (pairIso k z (faces e.hom (fixedFaces k p T x)))
  rw [fixed_square, ← square, compare]

def atChart (M : (Z).Modules) (x : C₀ k M) (i : Side.{u}) : S k M (chart k i) :=
  match i with
  | .zero => x.1
  | .infinity => x.2

def coord (x : DeRham.Pairs k) (i : Side.{u}) : Cech.Chart k i :=
  match i with
  | .zero => x.1
  | .infinity => x.2

theorem read_proj (h : ∀ i, e.hom ≫ proj k z i = (downstairs k t).proj i)
    (x : C₀ k (Global.term k p t)) (i : Side.{u}) :
    chartRes k i (coord k (readPair k p e x) i) =
      act ((downstairs k t).proj i) (chart k i) (atChart k T (fixedFaces k p T x) i) := by
  rw [← h i]
  cases i
  · exact pair_left k z (faces e.hom (fixedFaces k p T x))
  · exact pair_right k z (faces e.hom (fixedFaces k p T x))

end
end GLC1.ProjectiveLine.Cartier.Pushed
