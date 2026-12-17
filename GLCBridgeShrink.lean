import GLCBridgeTime
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}
variable {F : ℕ → Kan.{u}} {f : ∀ j, F j ⟶ F (j+1)}
variable {b d : Data f 0}
open CoherentNerve.Span.Under (pathFiber baseMap pathMap fixed pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open PathExtension (endpoint)
open Straight (watch pack watch_pre watch_pack family_ext)
variable {P Q : SSet.{u}}

def moveChart (H : Fiber b d ⊗ I ⟶ Fiber b d) (c : Chart (Fiber b d) n) (τ : Time.{u} n) :
    Chart (Fiber b d) n where
  val i := {
    app t p := H.app t ((c.val i).app t p,tick τ p)
    naturality := by
      intro t s φ
      funext p
      refine Eq.trans ?_ (congrFun (H.naturality φ) ((c.val i).app t p,tick τ p))
      exact congrArg (fun z => H.app s (z,tick τ ((link i).map φ p)))
        (congrFun ((c.val i).naturality φ) p) }
  law := by
    intro i j
    apply NatTrans.ext
    funext t p
    have e : (c.val j).app t (Right.join p.1 p.2) = (c.val i).app t p.1 :=
      congrFun (NatTrans.congr_app (c.law i j) t) p
    change H.app t ((c.val j).app t (Right.join p.1 p.2),tick τ (Right.join p.1 p.2)) = _
    rw [e,tick_join]
    rfl

def constant (e : 𝟙_ SSet ⟶ Fiber b d) (n : ℕ) : Chart (Fiber b d) n where
  val _ := ChosenFiniteProducts.toUnit _ ≫ e
  law _ _ := rfl

def center (e : 𝟙_ SSet ⟶ Fiber b d) : 𝟙_ SSet ⟶ Out b d where
  app t _ := (charts b d _).symm (constant e t.unop.len)
  naturality := by
    intro t s φ
    funext z
    apply (charts b d s.unop.len).injective
    apply Chart.ext
    funext i
    change ((charts b d _) ((charts b d _).symm (constant e _))).val i =
      (charts b d _ ((Out b d).map (arr φ.unop).op _)).val i
    rw [Equiv.apply_symm_apply,chart_map,Equiv.apply_symm_apply]
    rfl

set_option maxHeartbeats 700000 in
def deformation (H : Fiber b d ⊗ I ⟶ Fiber b d) : Out b d ⊗ I ⟶ Out b d where
  app t z := (charts b d _).symm (moveChart H (charts b d t.unop.len z.1) z.2)
  naturality := by
    intro t s φ
    funext z
    let θ := arr φ.unop
    apply (charts b d s.unop.len).injective
    apply Chart.ext
    funext i
    change (charts b d _ ((charts b d _).symm
      (moveChart H (charts b d s.unop.len ((Out b d).map θ.op z.1)) (I.map θ.op z.2)))).val i =
      (charts b d s.unop.len ((Out b d).map θ.op ((charts b d t.unop.len).symm (moveChart H (charts b d t.unop.len z.1) z.2)))).val i
    rw [Equiv.apply_symm_apply,chart_map,Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext q p
    change H.app q (((charts b d s.unop.len ((Out b d).map θ.op z.1)).val i).app q p,
      tick (I.map θ.op z.2) p) = _
    rw [chart_map,tick_push]
    rfl

set_option maxHeartbeats 600000 in
theorem shrinks (h : Reflection.contracts (Fiber b d)) : Cylinder.Shrinks (Out b d) := by
  obtain ⟨e,H,h0,h1⟩ := h
  refine ⟨center e,deformation H,?_,?_⟩
  · intro t z
    apply (charts b d t.unop.len).injective
    change charts b d t.unop.len ((charts b d t.unop.len).symm (moveChart H (charts b d t.unop.len z) (clock t 0))) = _
    rw [Equiv.apply_symm_apply]
    apply Chart.ext
    funext i
    apply NatTrans.ext
    funext s p
    change H.app s (_,tick (clock _ 0) p) = _
    rw [tick_const]
    exact congrFun (NatTrans.congr_app h1 s) _
  intro t z
  apply (charts b d t.unop.len).injective
  change charts b d t.unop.len ((charts b d t.unop.len).symm (moveChart H (charts b d t.unop.len z) (clock t 1))) =
    charts b d t.unop.len ((charts b d t.unop.len).symm (constant e t.unop.len))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  apply Chart.ext
  funext i
  apply NatTrans.ext
  funext s p
  change H.app s (_,tick (clock _ 1) p) = _
  rw [tick_const]
  exact congrFun (NatTrans.congr_app h0 s) _

end GLCFoundations.Spaces.Bridge
