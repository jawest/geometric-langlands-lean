import GLCAssembleVertex

/-! # Every boundary lifts from the span of apexes -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open Shell (source)
open Span.Under (Joined)
namespace Frame
variable (F : Frame P X Y B S)

variable {F} (w : Shell F.bridge n)

theorem old_based : (w.map F.old).Based F.x := fun j => (w.face j).sx
theorem new_based : (w.map F.new).Based F.y := fun j => (w.face j).sy
theorem low_based : (w.map F.low).Based F.α := fun j =>
  (first_edge (w.face j).tracks.left).trans (w.face j).tracks.front
theorem high_based : (w.map F.high).Based F.β := fun j =>
  (first_edge (w.face j).tracks.right).trans (w.face j).tracks.other

theorem low_match {a : X _⦋n+2⦌} (h : (w.map F.old).Matches a) :
    ((w.map F.low).map (Dmap (drop B))).Matches (F.a.app _ a) := by
  intro j
  exact ((FunctorToTypes.naturality _ _ (Dmap F.a) (SimplexCategory.δ j).op a).symm.trans
    (congrArg (F.a.app _) (h j))).trans (w.face j).low.symm

theorem high_match {a : Y _⦋n+2⦌} (h : (w.map F.new).Matches a) :
    ((w.map F.high).map (Dmap (drop B))).Matches (F.b.app _ a) := by
  intro j
  exact ((FunctorToTypes.naturality _ _ (Dmap F.b) (SimplexCategory.δ j).op a).symm.trans
    (congrArg (F.b.app _) (h j))).trans (w.face j).high.symm

theorem diag_match {u : B _⦋n+3⦌} (hu : (w.map F.low).Matches u) :
    ((w.map F.high).map (drop (D B))).Matches ((drop (D B)).app (op ⦋n+1⦌) u) := by
  intro j
  refine ((w.map F.low).project _ hu j).trans ?_
  exact (Span.Under.seam_app _).trans ((w.face j).tracks.shared.trans
    (Span.Under.seam_app _).symm)

theorem witness {a : X _⦋n+2⦌} {b : Y _⦋n+2⦌} {u v : B _⦋n+3⦌}
    (ha : (w.map F.old).Matches a) (hb : (w.map F.new).Matches b)
    (hu : (w.map F.low).Matches u) (hv : (w.map F.high).Matches v)
    (l : B.δ 0 u = F.a.app _ a) (r : B.δ 0 v = F.b.app _ b)
    (s : (drop (D B)).app (op ⦋n+1⦌) v = (drop (D B)).app (op ⦋n+1⦌) u) :
    ∃ z, w.Matches z ∧ z.old = a ∧ z.new = b ∧ z.tracks.left = u ∧ z.tracks.right = v := by
  have sx := (source_tail a).trans ((congrArg (source X n) (ha 0)).trans (old_based w 0))
  have sy := (source_tail b).trans ((congrArg (source Y n) (hb 0)).trans (new_based w 0))
  have su := (first_edge u).symm.trans ((source_tail (X := D B) u).trans
    ((congrArg (source (D B) n) (hu 0)).trans (low_based w 0)))
  have sv := (first_edge v).symm.trans ((source_tail (X := D B) v).trans
    ((congrArg (source (D B) n) (hv 0)).trans (high_based w 0)))
  rw [Span.Under.seam_app,Span.Under.seam_app] at s
  let z : Witness F (n+1) := ⟨a,b,⟨u,v,su,sv,s.symm⟩,sx,sy,l,r⟩
  exact ⟨z,fun j => Witness.ext (ha j) (hb j) (Joined.ext (hu j) (hv j)),rfl,rfl,rfl,rfl⟩

variable (F)

theorem span_covers (h : F.Lifts) : Covers F.toSpan := by
  refine ⟨F.span_point h,?_⟩
  intro n w q e
  have el : ((w.map F.low).map (Dmap (Dmap F.t))).Matches q.left :=
    fun j => congrArg Joined.left (e j)
  have er : ((w.map F.high).map (Dmap (Dmap F.t))).Matches q.right :=
    fun j => congrArg Joined.right (e j)
  have em : ((w.map F.old).map (Dmap (F.a ≫ F.t))).Matches (S.δ 0 q.left) := by
    intro j
    refine (((w.map F.low).map (Dmap (Dmap F.t))).project (Dmap (drop S)) el j).trans ?_
    exact (FunctorToTypes.naturality _ _ F.t (SimplexCategory.δ 0).op _).symm.trans
      (congrArg (F.t.app _) (w.face j).low)
  obtain ⟨a,ha,ea⟩ := Shell.lift_front _ h.old (old_based w) _ em
  obtain ⟨u,hu,lu,pu⟩ := Shell.lift_second h.overlap _ (low_based w) _ (low_match w ha) _ el ea.symm
  let d := (drop (D B)).app (op ⦋n+1⦌) u
  let v := (w.map F.high).cone d (high_based w) (diag_match w hu)
  have hv : v.Based (src F.β) := by
    intro j
    induction j using Fin.cases with
    | zero =>
      change source B _ d = _
      rw [source_diag,← first_edge,source_tail (X := D B),hu 0,low_based w 0]
      exact F.same
    | succ j =>
      change source B _ (w.face j).tracks.right = _
      exact (source_tail (w.face j).tracks.right).trans (by
        have p := source_diag (w.face j).tracks.right
        rw [(w.face j).tracks.other] at p
        exact p)
  have ev : (v.map (Dmap F.t)).Matches q.right := by
    intro j
    induction j using Fin.cases with
    | zero =>
      rw [D_face]
      have t := q.shared.symm
      rw [Span.Under.seam_face,← pu] at t
      refine t.trans ?_
      exact (FunctorToTypes.naturality _ _ F.t (SimplexCategory.δ (0 : Fin (n+3)).succ).op u).symm.trans
        (congrArg (F.t.app _) (D_face (X := B) 0 u).symm)
    | succ j =>
      have t := er j
      rw [D_face] at t
      exact t
  obtain ⟨v',hv',pv⟩ := v.lift_front h.overlap hv _ ev
  obtain ⟨tv,sv⟩ := (Shell.cone_matches _ _ _ _ _).mp hv'
  have eb : ((w.map F.new).map (Dmap F.b)).Matches (B.δ 0 v') := by
    intro j
    exact ((w.map F.high).project (Dmap (drop B)) tv j).trans (w.face j).high
  obtain ⟨b,hb,pb⟩ := Shell.lift_front _ h.rim (new_based w) _ eb
  obtain ⟨z,hz,_,_,ez,tz⟩ := witness w ha hb hu tv lu pb.symm sv
  exact ⟨z,hz,Joined.ext ((congrArg (F.t.app _) ez).trans pu) ((congrArg (F.t.app _) tz).trans pv)⟩

end Frame
end GLCFoundations.CoherentNerve.Cocones.Assembly
