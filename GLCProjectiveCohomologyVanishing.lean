import GLCProjectiveCohomologyAcyclic
import GLCProjectiveCohomologyOpen
import Mathlib.AlgebraicGeometry.Noetherian

/-! Check both acyclicity inputs on the actual two-chart model, using its finite affine cover. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open AlgebraicGeometry TwoChart Equalizer Resolution
open GLCAffineCartier.Forms

theorem pairs_prod {Y : Scheme.{u}} (P Q : Y.Modules) (hp : PairwiseLifts (underlying P))
    (hq : PairwiseLifts (underlying Q)) : PairwiseLifts (underlying (P ⨯ Q)) := by
  let F := SheafOfModules.toSheaf Y.ringCatSheaf
  let l : P ⟶ P ⨯ Q := prod.lift (𝟙 P) 0
  let r : Q ⟶ P ⨯ Q := prod.lift 0 (𝟙 Q)
  have sum : (F.map prod.fst ≫ F.map l) + (F.map prod.snd ≫ F.map r) = 𝟙 _ := by
    have h : prod.fst ≫ l + prod.snd ≫ r = 𝟙 (P ⨯ Q) := by
      apply Limits.prod.hom_ext <;> simp [Preadditive.add_comp, l, r]
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, h, F.map_id]
  intro U V x
  obtain ⟨a, b, ha⟩ := hp U V (app (F.map prod.fst) _ x)
  obtain ⟨c, d, hc⟩ := hq U V (app (F.map prod.snd) _ x)
  refine ⟨app (F.map l) U a + app (F.map r) U c, app (F.map l) V b + app (F.map r) V d, ?_⟩
  rw [map_add, map_add, add_sub_add_comm, natural, natural, natural, natural,
    ← map_sub, ← map_sub, ha, hc]
  exact congrArg (fun m : F.obj (P ⨯ Q) ⟶ F.obj (P ⨯ Q) => app m _ x) sum

variable (k : Type u) [Field k]
local notation "L" => model k

theorem noetherian : NoetherianSpace (model k) := by
  letI : Finite Side.{u} := Finite.of_surjective
    (fun b : Bool => if b then Side.infinity else Side.zero) (by
      intro i
      cases i
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩)
  have h : (⋃ i : Side.{u}, Set.range (chartMap k i).base) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (chartMap_cover k x)
  apply noetherian_univ_iff.mp
  rw [← h]
  haveI he : ∀ i : Side.{u}, NoetherianSpace (Set.range (chartMap k i).base) :=
    fun i => NoetherianSpace.range _ (chartMap k i).base.hom.continuous
  exact NoetherianSpace.iUnion _

theorem chart_pairs (i : Side.{u}) : PairwiseLifts (underlying (chartPush k i)) :=
  pairs_push (chartMap k i) (Twist.chartLine k)
    (pairs_iso GLCAffineTildeUnit.sheafIso (pairs_line k))

theorem overlap_pairs : PairwiseLifts (underlying (overlapPush k)) :=
  pairs_push (inclusion k) (Twist.restricted k Side.zero)
    (pairs_iso (Twist.trivial _) (pairs_open (Twist.projection k Side.zero) (pairs_line k)))

theorem charts_acyclic : Acyclic (underlying (terms k)) := by
  letI := noetherian k
  exact acyclic_of_pairs _ (pairs_prod _ _ (chart_pairs k .zero) (chart_pairs k .infinity))

theorem overlap_acyclic : Acyclic (underlying (overlapPush k)) := by
  letI := noetherian k
  exact acyclic_of_pairs _ (overlap_pairs k)

end
end GLC1.ProjectiveLine.Cohomology
