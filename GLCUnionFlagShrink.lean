import GLCUnionFlagChart
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution

variable {J : Type u} {k : Type u} [Field k] {F : J → Ch k} {A : Ch k}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F A) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

open CoherentNerve.Span.Under (pathFiber baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Bridge (Chart)
variable {P Q : SSet.{u}}

open Bridge (tick tick_join tick_const tick_push)
def moveChart (H : Fiber b d ⊗ I ⟶ Fiber b d) (c : Chart (Fiber b d) n) (τ : Bridge.Time.{u} n) :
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
    change charts b d t.unop.len ((charts b d t.unop.len).symm (moveChart H (charts b d t.unop.len z) (Span.clock t 0))) = _
    rw [Equiv.apply_symm_apply]
    apply Chart.ext
    funext i
    apply NatTrans.ext
    funext s p
    change H.app s (_,tick (Span.clock _ 0) p) = _
    rw [tick_const]
    exact congrFun (NatTrans.congr_app h1 s) _
  intro t z
  apply (charts b d t.unop.len).injective
  change charts b d t.unop.len ((charts b d t.unop.len).symm (moveChart H (charts b d t.unop.len z) (Span.clock t 1))) =
    charts b d t.unop.len ((charts b d t.unop.len).symm (constant e t.unop.len))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  apply Chart.ext
  funext i
  apply NatTrans.ext
  funext s p
  change H.app s (_,tick (Span.clock _ 1) p) = _
  rw [tick_const]
  exact congrFun (NatTrans.congr_app h0 s) _


end Resolution
end GLCFoundations.Spaces.Subsets
