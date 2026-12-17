import GLCWeightTrack

/-! # A moving parameter and a genuinely nondegenerate internal track over ℚ -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right

namespace Rational
open FieldStages.Rational (U)
open Outgoing.Rational (edge nondegenerate)

abbrev vertex := fromEnd U U BK.Rational.vertex
abbrev path := fromEnd U U BK.Rational.path

theorem moving : ¬ ∃ y, (fiber U U).σ 0 y = path := by
  rintro ⟨y,e⟩
  apply BK.Rational.moving
  refine ⟨toEnd U U y,?_⟩
  have h := congrArg ULift.down (congrFun ((compare U U).naturality (SimplexCategory.σ 0).op) y)
  change toEnd U U ((fiber U U).σ 0 y) = (BK.total U U).σ 0 (toEnd U U y) at h
  rw [← h,e,path,to_from]

abbrev transitionFlag (j : vectors U) (a : BK.node U j) :=
  BK.slide {j} (BK.atObject {j} a (op ⦋1⦌)) (ULift.up (𝟙 ⦋1⦌))

theorem detects (j : vectors U) (a : BK.node U j) (h : a.left.unop ≠ {j}) :
    ((orient (piece U U j)).app (op ⦋1⦌)).hom
      (trace U U ((fiber U U).σ 0 vertex) j (transitionFlag j a)) = edge j := by
  change ((orient (piece U U j)).app (op ⦋1⦌)).hom (trace U U ((fiber U U).map (SimplexCategory.σ 0).op
    (fromEnd U U BK.Rational.vertex)) j (transitionFlag j a)) = _
  rw [resize_fromEnd,trace_fromEnd,sample,BK.get_map]
  unfold BK.Rational.vertex
  rw [BK.sample_get]
  change (show Δ[1] ⟶ BK.coord U U j from SSet.yonedaEquiv.symm (Outgoing.Rational.edge j)).app (op ⦋1⦌)
    ((BK.detect {j}).app (op ⦋1⦌) (transitionFlag j a)) = _
  rw [transitionFlag,BK.detect_slide _ _ h]
  exact SSet.yonedaEquiv.apply_symm_apply (show (BK.coord U U j) _⦋1⦌ from Outgoing.Rational.edge j)

theorem internal_edge (j : vectors U) :
    ∃ a : BK.node U j, a.left.unop ≠ {j} ∧
      ¬ ∃ y, (BK.coord U U j).σ 0 y =
        trace U U ((fiber U U).σ 0 vertex) j (transitionFlag j a) := by
  obtain ⟨a,h⟩ := BK.Rational.larger j
  refine ⟨a,h,?_⟩
  rintro ⟨y,e⟩
  have l := detects j a h
  rw [← e] at l
  exact nondegenerate j ⟨y,(orient_degenerate (piece U U j) y).symm.trans l⟩

theorem outside : ¬ ∃ x, (strictFamily U U).app (op ⦋0⦌) x = vertex := by
  rintro ⟨x,e⟩
  apply BK.Rational.outside_image
  refine ⟨x.down,?_⟩
  exact (to_from U U ((BK.forward U U).app (op ⦋0⦌) x.down)).symm.trans
    ((congrArg (toEnd U U) e).trans (to_from U U BK.Rational.vertex))

end Rational
end GLCFoundations.FieldStages.Weights
