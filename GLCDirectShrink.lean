import GLCDirectBack
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Direct
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open CoherentNerve.Span (bump shift)
open Telescope (upPath)
open Spaces.Subsets (Word send before lo hi splice splitIso splice_pre splice_post splice_map splice_sides sides_splice sides)
variable {k : Type u} [Field k]

open Sums (atPt Cell Port onTail tail_pad bumped)
open CoherentNerve.Span (same_val direct clock stem_unique stem bit)
open EndpointPath (I)
open Telescope (start)
open Spaces.Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate frontPt zero drop single)
variable {J : Type u} {D : Finset J ⥤ Ch k} {F : J → Ch k}
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i j : V.{u} n} {l l' : V.{u} p} {s : Word J p}
variable {X Y Z : Ch k} {P Q : SSet.{u}}
variable {b d : Data D 0}

open scoped ZeroObject
open Sums (inj merge merge_pre)
open Spaces.Subsets.Resolution (bar Token Rel gen_surj tok_eq climb)
open Spaces (maps)
open scoped Spaces
open MonoidalClosed (curry uncurry uncurry_eq uncurry_natural_left uncurry_curry uncurry_injective)
open Spaces.Subsets.Resolution (ev_curry nat)
open FiniteSupport (inc)

variable {z : Data (sums F) 0}
open PathExtension (endpoint)
open CoherentNerve.Span.Under (pathFiber pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Spaces.Bridge (Chart)
open Spaces.Bridge (tick tick_join tick_const tick_push)
variable {K : SSet.{u}}

def moveChart (H : K ⊗ I ⟶ K) (c : Chart (K) n) (τ : Spaces.Bridge.Time.{u} n) :
    Chart (K) n where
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

def still (e : 𝟙_ SSet ⟶ K) (n : ℕ) : Chart (K) n where
  val _ := ChosenFiniteProducts.toUnit _ ≫ e
  law _ _ := rfl


def center (e : 𝟙_ SSet ⟶ Fiber z) : 𝟙_ SSet ⟶ Out (root F) z where
  app t _ := restore (still e t.unop.len)
  naturality := by
    intro t s φ
    funext x
    exact restore_map (e := still e s.unop.len) (c := still e t.unop.len) (arr φ.unop) (fun _ => rfl)

def deformation (H : Fiber z ⊗ I ⟶ Fiber z) : Out (root F) z ⊗ I ⟶ Out (root F) z where
  app t x := restore (moveChart H (chart (n := t.unop.len) x.1) x.2)
  naturality := by
    intro t s φ
    funext x
    let θ := arr φ.unop
    refine restore_map (e := moveChart H (chart ((Out (root F) z).map θ.op x.1)) (I.map θ.op x.2))
      (c := moveChart H (chart (n := t.unop.len) x.1) x.2) θ ?_
    intro i
    apply NatTrans.ext
    funext q p
    change H.app q (((chart ((Out (root F) z).map θ.op x.1)).val i).app q p,
      tick (I.map θ.op x.2) p) = _
    rw [chart_map,tick_push]
    rfl

theorem shrinks (z : Data (sums F) 0) : Cylinder.Shrinks (Out (root F) z) := by
  obtain ⟨e,H,h0,h1⟩ := contracts z
  refine ⟨center e,deformation H,?_,?_⟩
  · intro t x
    refine Eq.trans ?_ (restore_chart (n := t.unop.len) x)
    change restore (moveChart H (chart (n := t.unop.len) x) (Span.clock t 0)) = _
    apply congrArg restore
    apply Chart.ext
    funext i
    apply NatTrans.ext
    funext s p
    change H.app s (_,tick (Span.clock _ 0) p) = _
    rw [tick_const]
    exact congrFun (NatTrans.congr_app h1 s) _
  intro t x
  change restore (moveChart H (chart (n := t.unop.len) x) (Span.clock t 1)) =
    restore (still e t.unop.len)
  apply congrArg restore
  apply Chart.ext
  funext i
  apply NatTrans.ext
  funext s p
  change H.app s (_,tick (Span.clock _ 1) p) = _
  rw [tick_const]
  exact congrFun (NatTrans.congr_app h0 s) _

end GLCFoundations.FieldStages.Weights.Direct
