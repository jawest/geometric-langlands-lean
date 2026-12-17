import GLCSweepWitness
import GLCSweepRational

/-! # The reverse composite changes a rational mixed two-simplex -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

namespace Detector
open FieldStages.Rational (U)
open CochainComplex.HomComplex

abbrev source := test U U triangle triangle_face
abbrev target := atTime U U source (SimplexCategory.const _ _ 1)
abbrev single (j : vectors U) : StringOf U 0 :=
  (CategoryTheory.Functor.const _).obj ({j} : Finset (vectors U))

def observe (c : (fiber U U) _⦋2⦌) (j : vectors U) (b : Bool) :
    Cochain (Outgoing.cell U j) U (-2) :=
  (simplexRead ℚ (Outgoing.cell U j) U 2).hom
    ((BK.part U U (BK.atom U j) (BK.member U j)).app (op ⦋2⦌)
      (read U U c (single j) (testPath b)))

theorem before (j : vectors U) (b : Bool) :
    observe source j b = (simplexRead ℚ (Outgoing.cell U j) U 2).hom
      ((BK.coord U U j).map (paint (testPath.{0} b)).op
        ((BK.proj U U j).app (op ⦋2⦌) triangle)) := by
  rw [observe,source,read_test,painted]
  let θ := (paint (testPath.{0} b)).op
  have e := congrFun (NatTrans.congr_app (BK.part_inc U U (BK.atom U j) (BK.member U j))
    (op ⦋2⦌)) ((BK.whole U U).map θ triangle)
  exact congrArg ((simplexRead ℚ (Outgoing.cell U j) U 2).hom)
    (e.trans (FunctorToTypes.naturality _ _ (BK.proj U U j) θ triangle))

theorem before_true (j : vectors U) : observe source j true = cochain j := by
  rw [before,paint_full,op_id,FunctorToTypes.map_id_apply]
  exact triangle_read j

theorem before_false (j : vectors U) : observe source j false = 0 := by
  rw [before,paint_thin,op_comp,FunctorToTypes.map_comp_apply]
  exact simplexRead_degenerate ℚ (Outgoing.cell U j) U (1 : Fin 2)
    ((BK.coord U U j).δ 2 ((BK.proj U U j).app (op ⦋2⦌) triangle))

theorem after (j : vectors U) : observe target j true = observe target j false := by
  rw [target,one,observe,observe,read_section,read_section,read_cuts U U (single j)
    (toEnd U U source) (testPath true) (testPath false) same_cuts]

theorem changed (j : vectors U) :
    observe source j true ≠ observe source j false ∧
    observe target j true = observe target j false ∧
    ∃ b, observe source j b ≠ observe target j b := by
  have e : observe source j true ≠ observe source j false := by
    rw [before_true,before_false]; exact nonzero j
  refine ⟨e,after j,?_⟩
  by_contra! h
  exact e ((h true).trans ((after j).trans (h false).symm))

theorem moves : source ≠ target := by
  obtain ⟨j,_⟩ := Outgoing.Rational.outside ∅
  obtain ⟨b,h⟩ := (changed j).2.2
  exact fun e => h (congrArg (fun c => observe c j b) e)

end Detector
end GLCFoundations.FieldStages.Weights.Sweep
