import GLCAffineCartierOnCharts

/-! Compute both natural isomorphisms. The module unit starts by choosing
a recovery of the sheaf, applies the matching unit, and inserts the
connection recovery. The counit removes those comparisons in reverse. -/

open CategoryTheory
namespace GLCAffineCartier.ChartAffine
open Recovery TwoChart
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

section
universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
  (L : A ≌ B) (T : A ≌ C) (R : C ≌ D)

private theorem unit_at (M : B) :
    (L.symm.trans (T.trans R)).unit.app M = L.counitInv.app M ≫
      L.functor.map (T.unit.app (L.inverse.obj M) ≫
        T.inverse.map (R.unit.app (T.functor.obj (L.inverse.obj M)))) := by
  simp [Equivalence.unit, Equivalence.counitInv, Equivalence.trans, Equivalence.symm]

private theorem counit_at (N : D) :
    (L.symm.trans (T.trans R)).counit.app N =
      R.functor.map (T.functor.map (L.unitInv.app (T.inverse.obj (R.inverse.obj N))) ≫
        T.counit.app (R.inverse.obj N)) ≫ R.counit.app N := by
  simp [Equivalence.counit, Equivalence.unitInv, Equivalence.trans, Equivalence.symm]

end

universe u
variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "L" => onChartsEquivalence k
local notation "T" => matchingEquivalence k p
local notation "R" => flatEquivalence k p

theorem unit_component (M : (OnCharts k).FullSubcategory) :
    (moduleRoundTrip k p).hom.app M = (L).counitInv.app M ≫
      (L).functor.map ((T).unit.app ((L).inverse.obj M) ≫
        (T).inverse.map ((R).unit.app ((T).functor.obj ((L).inverse.obj M)))) :=
  unit_at L T R M

theorem counit_component (N : FlatSheaf k p) :
    (flatRoundTrip k p).hom.app N =
      (R).functor.map ((T).functor.map ((L).unitInv.app ((T).inverse.obj ((R).inverse.obj N))) ≫
        (T).counit.app ((R).inverse.obj N)) ≫ (R).counit.app N :=
  counit_at L T R N

end
end GLCAffineCartier.ChartAffine
