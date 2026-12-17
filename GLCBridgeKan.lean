import GLCBridgeShrink
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open CoherentNerve
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

open Span.Under (pathFiber fixed baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_eval run_pre)
open Factor (start_value end_value)
theorem fiber_kan [SSet.KanComplex X] [SSet.KanComplex Y] (g : X ⟶ Y) (y : Y _⦋0⦌) :
    SSet.KanComplex (pathFiber g y) := by
  apply kan_of_horns
  intro n i a
  obtain ⟨u,hu⟩ := SSet.KanComplex.hornFilling (a ≫ baseMap g y)
  let b : Fin 2 → (Δ[n+1] ⟶ Y) := ![fixed y _,u ≫ g]
  obtain ⟨w,hw,ew⟩ := Straight.extend_paths i (run (a ≫ pathMap g y)) b (by
    intro j
    rw [run_eval,assoc,← run_eval]
    fin_cases j
    · change a ≫ endpoint _ 0 ≫ run _ = _
      rw [start_value]
      rfl
    change a ≫ endpoint _ 1 ≫ run _ = _
    rw [end_value,← assoc,hu,assoc]
    rfl)
  refine ⟨pairPath g y u w (ew 0) (ew 1),path_ext _ _ ?_ ?_⟩
  · rw [assoc,pairPath_base,hu]
  rw [assoc,run_pre,pairPath_run,hw]

abbrev large (X : SSet.{u}) := SSet.uliftFunctor.{u+1}.obj X

theorem large_kan [SSet.KanComplex X] : SSet.KanComplex (large X) := by
  apply kan_of_horns
  intro n i a
  let b : (Λ[n+1,i] : SSet.{u}) ⟶ X := {
    app t x := (a.app t ⟨ULift.up x.val.down,x.property⟩).down
    naturality := fun _ _ φ => funext fun x => congrArg ULift.down
      (congrFun (a.naturality φ) ⟨ULift.up x.val.down,x.property⟩) }
  obtain ⟨u,h⟩ := SSet.KanComplex.hornFilling b
  refine ⟨{app := fun t x => ULift.up (u.app t (ULift.up x.down))
           naturality := fun _ _ φ => funext fun x => congrArg ULift.up
            (congrFun (u.naturality φ) (ULift.up x.down))},?_⟩
  apply NatTrans.ext
  funext t x
  exact congrArg ULift.up (congrFun (NatTrans.congr_app h.symm t) ⟨ULift.up x.val.down,x.property⟩)

theorem large_contract (h : Reflection.contracts X) : Reflection.contracts (large X) := by
  obtain ⟨c,H,h0,h1⟩ := h
  refine ⟨{app := fun t _ => ULift.up (c.app t PUnit.unit)
           naturality := fun _ _ φ => funext fun _ => congrArg ULift.up
            (congrFun (c.naturality φ) PUnit.unit)},
    {app := fun t z => ULift.up (H.app t (z.1.down,ULift.up z.2.down))
     naturality := fun _ _ φ => funext fun z => congrArg ULift.up
      (congrFun (H.naturality φ) (z.1.down,ULift.up z.2.down))},?_,?_⟩
  · exact NatTrans.ext (funext fun t => funext fun z =>
      congrArg ULift.up (congrFun (NatTrans.congr_app h0 t) z.down))
  exact NatTrans.ext (funext fun t => funext fun z =>
    congrArg ULift.up (congrFun (NatTrans.congr_app h1 t) z.down))

end GLCFoundations.Spaces.Bridge
