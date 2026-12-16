import GLCProjectiveLinePowerTwist

/-! The affine comparisons for the power map intertwine the actual
two-chart transitions and give a frame-independent overlap isomorphism. -/

open CategoryTheory AlgebraicGeometry Polynomial
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCSchemeModuleScalar
set_option warningAsError true
set_option maxHeartbeats 700000

namespace GLC1.ProjectiveLine.Power
noncomputable section
universe u
open TwoChart Twist Equalizer
variable (k : Type u) [Field k] (p : ℕ)

/-- Pull back the actual transition of the two glued sheaves and compare
under the restrictions of the affine-line isomorphisms. -/
theorem transition_square (n : ℤ) :
    (pull (overlap k p)).map
        ((Charts.infinityOverlap k n).inv ≫ (Charts.zeroOverlap k n).hom) ≫
      (overlapComparison k p Side.zero).hom =
    (overlapComparison k p Side.infinity).hom ≫
      (Charts.infinityOverlap k (p * n)).inv ≫ (Charts.zeroOverlap k (p * n)).hom := by
  rw [Charts.transition, Charts.transition, ← cancel_mono (trivial (projection k Side.zero)).hom,
    Category.assoc, overlap_frame, ← Category.assoc, ← Functor.map_comp,
    change_frame, Functor.map_comp, Category.assoc, pullUnitIso_scalar, overlap_power,
    Category.assoc (overlapComparison k p Side.infinity).hom, change_frame,
    ← Category.assoc (overlapComparison k p Side.infinity).hom, overlap_frame, Category.assoc]

def chartIso (i : Side.{u}) (n : ℤ) :
    (pull (chartMap k i)).obj (sheaf k n) ≅ chartLine k :=
  match i with
  | Side.zero => Charts.zeroIso k n
  | Side.infinity => Charts.infinityIso k n

/-- The actual pulled-back twist and twist pn are isomorphic on each affine chart. -/
def chartComparison (i : Side.{u}) (n : ℤ) :
    (pull (chartMap k i)).obj ((pull (powerMap k p)).obj (sheaf k n)) ≅
      (pull (chartMap k i)).obj (sheaf k (p * n)) :=
  pullSquare (chartMap k i) (powerMap k p) (chart k p) (chartMap k i)
      (chart_powerMap k p i) (sheaf k n) ≪≫
    (pull (chart k p)).mapIso (chartIso k i n) ≪≫ lineComparison k p ≪≫
    (chartIso k i (p * n)).symm

theorem inclusion_powerMap :
    inclusion k ≫ powerMap k p = overlap k p ≫ inclusion k := by
  rw [inclusion, Category.assoc, chart_powerMap, ← Category.assoc,
    ← overlap_projection, Category.assoc]

def overlapIsoAt (i : Side.{u}) (n : ℤ) :
    (pull (inclusion k)).obj (sheaf k n) ≅ restricted k i :=
  match i with
  | Side.zero => Charts.zeroOverlap k n
  | Side.infinity => Charts.infinityOverlap k n

def intersectionComparison (i : Side.{u}) (n : ℤ) :
    (pull (inclusion k)).obj ((pull (powerMap k p)).obj (sheaf k n)) ≅
      (pull (inclusion k)).obj (sheaf k (p * n)) :=
  pullSquare (inclusion k) (powerMap k p) (overlap k p) (inclusion k)
      (inclusion_powerMap k p) (sheaf k n) ≪≫
    (pull (overlap k p)).mapIso (overlapIsoAt k i n) ≪≫ overlapComparison k p i ≪≫
    (overlapIsoAt k i (p * n)).symm

/-- Both choices of overlap frame induce the same isomorphism. -/
theorem intersection_independent (n : ℤ) :
    intersectionComparison k p Side.zero n = intersectionComparison k p Side.infinity n := by
  apply Iso.ext
  simp only [intersectionComparison, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    overlapIsoAt]
  apply congrArg (fun t => (pullSquare (inclusion k) (powerMap k p) (overlap k p) (inclusion k)
    (inclusion_powerMap k p) (sheaf k n)).hom ≫ t)
  rw [← cancel_mono (Charts.zeroOverlap k (p * n)).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Category.assoc, Category.assoc, ← transition_square,
    Functor.map_comp, ← Category.assoc _ _ (overlapComparison k p Side.zero).hom,
    ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, (pull (overlap k p)).map_id, Category.id_comp]

end
end GLC1.ProjectiveLine.Power
