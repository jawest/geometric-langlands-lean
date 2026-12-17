import GLCAffineCartierChartOperators
import GLCAffineCartierChartTrips

/-! The signed realization has the same essential image as the original
operator realization. Its counit carries a section and its nonzero
derivative back to the original ones on any open. -/

open CategoryTheory AlgebraicGeometry Opposite
open GLC1.ProjectiveLine.TwoChart (model)
namespace GLCAffineCartier.ChartAffine
open Recovery Regular Descent TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "E" => flatEquivalence k p
local notation "F" => signedFunctor k p
local notation "G" => realizeConnections k p
local notation "Z" => model k

def comparison (A : FlatSheaf k p) : (F).obj A ≅ (G).obj (charts A) :=
  rebaseIso (A := (G).obj (charts A)) (frame A)

theorem operator_image (X : OperatorSheaf (model k)) :
    (F).essImage X ↔ (G).essImage X := by
  constructor
  · rintro ⟨A, ⟨e⟩⟩
    exact ⟨charts A, ⟨(comparison A).symm ≪≫ e⟩⟩
  · rintro ⟨P, ⟨e⟩⟩
    exact ⟨glued P, ⟨comparison (glued P) ≪≫ (G).mapIso ((E).unitIso.app P).symm ≪≫ e⟩⟩

def signedCartier (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    (OnCharts k).FullSubcategory ≌ (signedFunctor k p).EssImageSubcategory := by
  letI : (signedFunctor k p).toEssImage.IsEquivalence := {}
  exact (cartier k p).trans (signedFunctor k p).toEssImage.asEquivalence

def signedCounit (A : FlatSheaf k p) :
    (F).obj ((cartier k p).functor.obj ((cartier k p).inverse.obj A)) ≅ (F).obj A :=
  (F).mapIso ((flatRoundTrip k p).app A)

theorem counit_section (A : FlatSheaf k p) (U : (Z).Opens) (x : Sec (operator A).source U)
    (h : (operator A).op U x ≠ 0) :
    let B := (cartier k p).functor.obj ((cartier k p).inverse.obj A)
    ∃ y : Sec (operator B).source U,
      (signedCounit A).hom.base.val.app (op U) y = x ∧
      (signedCounit A).hom.form.val.app (op U) ((operator B).op U y) = (operator A).op U x ∧
      (operator B).op U y ≠ 0 :=
  operator_roundtrip (signedCounit A) U x h

end
end GLCAffineCartier.ChartAffine
