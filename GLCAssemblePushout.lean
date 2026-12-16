import GLCAssembleRestriction

/-! # Gluing colimit cocones over an actual pushout of indexing simplicial sets

Only one attaching map must be monic. The comparison edges lie in the
full cocone space on the intersection. The output preserves both
triangles of the chosen apex pushout, including their shared diagonal.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open Span.Under (RightInitial)
variable {K L R : SSet.{u}} {f : R ⟶ K} {g : R ⟶ L} {i : K ⟶ P} {j : L ⟶ P}
  (h : IsPushout f g i j) (d : P ⟶ S)
  (x : (under (i ≫ d)) _⦋0⦌) (y : (under (j ≫ d)) _⦋0⦌)
  (b : (under (f ≫ i ≫ d)) _⦋0⦌)


structure Comparisons (h : IsPushout f g i j) (d : P ⟶ S)
    (x : (under (i ≫ d)) _⦋0⦌) (y : (under (j ≫ d)) _⦋0⦌)
    (b : (under (f ≫ i ≫ d)) _⦋0⦌) where
  α : (under (f ≫ i ≫ d)) _⦋1⦌
  β : (under (f ≫ i ≫ d)) _⦋1⦌
  startL : src α = b
  startR : src β = b
  endL : (under _).δ 0 α = (restrict f rfl).app _ x
  endR : (under _).δ 0 β = (restrict g (boundary_eq h d)).app _ y

theorem comparisons (hb : IsColimitVertex _ b) : Nonempty (Comparisons h d x y b) := by
  have t := anchored_of_initial hb
  obtain ⟨a,l,r⟩ := t.edge ((restrict f rfl).app _ x)
  obtain ⟨a',l',r'⟩ := t.edge ((restrict g (boundary_eq h d)).app _ y)
  exact ⟨⟨a,a',l,l',r,r'⟩⟩

namespace Comparisons
variable {h d x y b} (c : Comparisons h d x y b)

def frame : Frame (under d) (under (i ≫ d)) (under (j ≫ d))
    (under (f ≫ i ≫ d)) S where
  l := restrict i rfl
  r := restrict j rfl
  a := restrict f rfl
  b := restrict g (boundary_eq h d)
  sq := pullback h d
  t := target _
  x := x
  y := y
  α := c.α
  β := c.β
  left := c.endL
  right := c.endR
  same := c.startL.trans c.startR.symm

theorem same_source : S.δ 1 c.frame.f = S.δ 1 c.frame.g :=
  (FunctorToTypes.naturality _ _ c.frame.t (SimplexCategory.δ 1).op _).symm.trans
    ((congrArg (c.frame.t.app _) c.frame.same).trans
      (FunctorToTypes.naturality _ _ c.frame.t (SimplexCategory.δ 1).op _))

theorem lifts [SSet.Quasicategory S] [Mono g] : c.frame.Lifts :=
  ⟨target_lifts (i ≫ d),target_lifts _,restrict_lifts g (boundary_eq h d)⟩

theorem anchors (hx : IsColimitVertex _ x) (hy : IsColimitVertex _ y)
    (hb : IsColimitVertex _ b) : c.frame.Anchors := by
  refine ⟨anchored_of_initial hx,anchored_of_initial hy,?_⟩
  change Anchored (src c.α)
  rw [c.startL]
  exact anchored_of_initial hb

/-- A specified apex pushout produces a universal cocone with the same
apex and the very same two coherent triangles, for any comparison edges. -/
theorem assemble [SSet.Quasicategory S] [Mono g]
    (hx : IsColimitVertex _ x) (hy : IsColimitVertex _ y) (hb : IsColimitVertex _ b)
    (Q : Square.Diagram S) (a : Square.Starts Q c.frame.f c.frame.g)
    (q : Square.IsPushout Q) :
    ∃ w : c.frame.bridge _⦋0⦌,
      c.frame.toSpan.app _ w = Square.cocone a ∧
      (target d).app _ (c.frame.toGlued.app _ w) =
        (Span.Under.target _ _).app _ (Square.cocone a) ∧
      IsColimitVertex d (c.frame.toGlued.app _ w) := by
  letI := under_quasi d
  obtain ⟨w,e⟩ := c.frame.span_point c.lifts (Square.cocone a)
  refine ⟨w,e,?_,c.frame.initial c.lifts (c.anchors hx hy hb) w ?_⟩
  · exact (congrFun (NatTrans.congr_app c.frame.apex_eq _) w).trans
      (congrArg ((Span.Under.target _ _).app _) e)
  rw [e]
  exact (Square.pushout_at a).mp q

end Comparisons

def HasPushouts (S : SSet.{u}) : Prop :=
  ∀ a b : S _⦋1⦌, S.δ 1 a = S.δ 1 b →
    ∃ Q : Square.Diagram S, Square.Starts Q a b ∧ Square.IsPushout Q

def HasColimit (d : P ⟶ S) : Prop := ∃ z, IsColimitVertex d z

include h in
theorem pushout_colimit [SSet.Quasicategory S] [Mono g] (hs : HasPushouts S)
    (hx : HasColimit (i ≫ d)) (hy : HasColimit (j ≫ d)) (hb : HasColimit (f ≫ i ≫ d)) :
    HasColimit d := by
  obtain ⟨x,ex⟩ := hx
  obtain ⟨y,ey⟩ := hy
  obtain ⟨b,eb⟩ := hb
  obtain ⟨c⟩ := comparisons h d x y b eb
  obtain ⟨Q,a,t⟩ := hs _ _ c.same_source
  obtain ⟨w,_,_,e⟩ := c.assemble ex ey eb Q a t
  exact ⟨_,e⟩

theorem attach_colimit [SSet.Quasicategory S] (hs : HasPushouts S)
    {a : (∂Δ[m] : SSet.{u}) ⟶ K} {s : Δ[m] ⟶ P}
    (sq : IsPushout a (∂Δ[m]).ι i s)
    (hx : HasColimit (i ≫ d)) (hb : HasColimit (a ≫ i ≫ d)) : HasColimit d :=
  pushout_colimit sq d hs hx ⟨_,simplex_colimit _⟩ hb

end GLCFoundations.CoherentNerve.Cocones.Assembly
