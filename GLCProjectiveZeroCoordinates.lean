import GLCProjectiveCartierTotalCoordinates

/-! Read the two twists directly on the chart opens and their intersection. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.RegularDR
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open AlgebraicGeometry Polynomial TwoChart Cartier Cartier.Direct Cartier.Pushed
variable (k : Type u) [Field k]
local notation "Z" => model k

open scoped Cech
variable {t : k[X]} {z : ℤ}
local notation "T" => Data.glued (downstairs k t)
variable (e : (downstairs k t).glued ≅ Equalizer.sheaf k z)

def readPair : C₀ k T ≃ₗ[k] DeRham.Pairs k :=
  let f : C₀ k T ≃ₗ[k] C₀ k (Equalizer.sheaf k z) :=
    { __ := faces e.hom
      invFun := faces e.inv
      left_inv x := congrArg (fun l => faces l x) e.hom_inv_id
      right_inv x := congrArg (fun l => faces l x) e.inv_hom_id }
  f.trans (pairIso k z)

def readEdge : C₁ k T ≃ₗ[k] Cech.Intersection k :=
  let f : C₁ k T ≃ₗ[k] C₁ k (Equalizer.sheaf k z) :=
    { __ := edge e.hom
      invFun := edge e.inv
      left_inv x := congrArg (fun l => edge l x) e.hom_inv_id
      right_inv x := congrArg (fun l => edge l x) e.inv_hom_id }
  f.trans (overlapIso k z)

theorem read_square (x : C₀ k T) :
    readEdge k e (δ _ x) = Cech.sectionDifference k z (readPair k e x) := by
  change overlapIso k z (edge e.hom (δ T x)) =
    Cech.sectionDifference k z (pairIso k z (faces e.hom x))
  rw [← square, compare]

theorem read_proj (h : ∀ i, e.hom ≫ proj k z i = (downstairs k t).proj i)
    (x : C₀ k T) (i : Side.{u}) :
    chartRes k i (coord k (readPair k e x) i) =
      act ((downstairs k t).proj i) (chart k i) (atChart k T x i) := by
  rw [← h i]
  cases i
  · exact pair_left k z (faces e.hom x)
  · exact pair_right k z (faces e.hom x)

end
end GLC1.ProjectiveLine.RegularDR
