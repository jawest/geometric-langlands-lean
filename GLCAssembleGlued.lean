import GLCAssembleSpan

/-! # Lifts towards the glued cocones from anchored boundary extensions

The local apexes may have different images on the overlap. Its own
universal cocone supplies the common diagonal and both triangles.
-/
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

structure Anchors (F : Frame P X Y B S) : Prop where
  old : Anchored F.x
  new : Anchored F.y
  overlap : Anchored (src F.α)

theorem triangle (u d a : B _⦋1⦌) (h : Anchored (src u)) (e : src d = src u)
    (l : B.δ 0 d = B.δ 0 a) (r : B.δ 0 u = B.δ 1 a) :
    ∃ q : B _⦋2⦌, B.δ 2 q = u ∧ B.δ 1 q = d ∧ B.δ 0 q = a := by
  let w : Shell (D B) 0 := ⟨Fin.cases d (fun _ => u),trivial⟩
  have b : w.Based (src u) := by
    intro j; fin_cases j
    · exact (source_zero _).trans e
    exact source_zero _
  have m : (w.map (drop B)).Matches a := by
    intro j; fin_cases j
    · exact l.symm
    exact r.symm
  obtain ⟨q,hq,pq⟩ := h.fill _ b _ m
  exact ⟨q,(D_face (X := B) 1 q).symm.trans (hq 1),(D_face (X := B) 0 q).symm.trans (hq 0),pq⟩

theorem glued_point (h : F.Anchors) (p : P _⦋0⦌) :
    ∃ z, F.toGlued.app _ z = p := by
  obtain ⟨x,hx,ex⟩ := h.old.edge (F.l.app _ p)
  obtain ⟨y,hy,ey⟩ := h.new.edge (F.r.app _ p)
  obtain ⟨d,hd,ed⟩ := h.overlap.edge (F.a.app _ (F.l.app _ p))
  have e := ed.trans (congrFun (NatTrans.congr_app F.sq.w _) p)
  obtain ⟨u,hu,tu,pu⟩ := triangle F.α d (F.a.app _ x) h.overlap hd
    (ed.trans ((congrArg (F.a.app _) ex.symm).trans (FunctorToTypes.naturality _ _ F.a _ _)))
    (F.left.trans ((congrArg (F.a.app _) hx.symm).trans (FunctorToTypes.naturality _ _ F.a _ _)))
  obtain ⟨v,hv,tv,pv⟩ := triangle F.β d (F.b.app _ y) (F.same ▸ h.overlap) (hd.trans F.same)
    (e.trans ((congrArg (F.b.app _) ey.symm).trans (FunctorToTypes.naturality _ _ F.b _ _)))
    (F.right.trans ((congrArg (F.b.app _) hy.symm).trans (FunctorToTypes.naturality _ _ F.b _ _)))
  let j : Joined F.α F.β 0 := ⟨u,v,by erw [Span.base_zero]; exact hu,
    by erw [Span.base_zero]; exact hv,by erw [Span.seam_zero]; exact tu.trans tv.symm⟩
  let z : Witness F 0 := ⟨x,y,j,(source_zero _).trans hx,(source_zero _).trans hy,pu,pv⟩
  exact ⟨z,Maps.ext F.sq ((F.old_eq z).trans ex) ((F.new_eq z).trans ey)⟩

theorem wing {a : B _⦋1⦌} (ha : Anchored (src a))
    (w : Shell (D (D B)) n) (hw : w.Based a)
    (d b : B _⦋n+2⦌) (hd : (w.map (drop (D B))).Matches d)
    (hb : (w.map (Dmap (drop B))).Matches b) (e : B.δ 0 d = B.δ 0 b) :
    ∃ u, w.Matches u ∧ B.δ 0 u = b ∧ (drop (D B)).app (op ⦋n+1⦌) u = d := by
  let v := w.cone d hw hd
  have s (j) : source B (n+1) (w.face j) = src a :=
    (source_tail (X := B) (w.face j)).trans ((source_diag (w.face j)).trans
      (congrArg (B.δ 1) ((first_edge _).symm.trans (hw j))))
  have hv : v.Based (src a) := by
    intro j
    induction j using Fin.cases with
    | zero =>
      change source B (n+1) d = _
      rw [source_tail,hd 0]
      exact (source_tail (X := B) (w.face 0)).symm.trans (s 0)
    | succ j => exact s j
  have m : (v.map (drop B)).Matches b := by
    intro j
    induction j using Fin.cases with
    | zero => exact e.symm
    | succ j =>
      have t := hb j
      rw [D_face] at t
      exact t
  obtain ⟨u,hu,r⟩ := ha.fill v hv _ m
  obtain ⟨q,k⟩ := (Shell.cone_matches _ _ _ _ _).mp hu
  exact ⟨u,q,r,k⟩

theorem glued_covers (h : F.Anchors) : Covers F.toGlued := by
  refine ⟨F.glued_point h,?_⟩
  intro n w p e
  have el : ((w.map F.old).map (drop X)).Matches (F.l.app _ p) :=
    fun j => ((w.map F.toGlued).project F.l e j).trans (F.old_eq _)
  have er : ((w.map F.new).map (drop Y)).Matches (F.r.app _ p) :=
    fun j => ((w.map F.toGlued).project F.r e j).trans (F.new_eq _)
  obtain ⟨x,hx,ex⟩ := h.old.fill _ (old_based w) _ el
  obtain ⟨y,hy,ey⟩ := h.new.fill _ (new_based w) _ er
  let v := (w.map F.low).map (drop (D B))
  have hv : v.Based (src F.α) := fun j =>
    (source_diag (w.face j).tracks.left).trans (congrArg (B.δ 1) (w.face j).tracks.front)
  have ev : (v.map (drop B)).Matches (F.a.app _ (F.l.app _ p)) := by
    intro j
    refine (((w.map F.old).map (drop X)).project F.a el j).trans ?_
    refine ((FunctorToTypes.naturality _ _ F.a (SimplexCategory.δ 0).op _).trans
      (congrArg (B.δ 0) (w.face j).low.symm)).trans ?_
    exact same_tail.trans (Span.Under.tail_app _).symm
  obtain ⟨d,hd,ed⟩ := h.overlap.fill v hv _ ev
  have ed' := ed.trans (congrFun (NatTrans.congr_app F.sq.w _) p)
  obtain ⟨u,hu,lu,su⟩ := wing h.overlap _ (low_based w) _ _ hd (low_match w hx)
    (ed.trans ((congrArg (F.a.app _) ex.symm).trans (FunctorToTypes.naturality _ _ F.a _ _)))
  have hd' : ((w.map F.high).map (drop (D B))).Matches d := by
    rw [← su]
    exact diag_match w hu
  obtain ⟨v',tv,rv,sv⟩ := wing (F.same ▸ h.overlap) _ (high_based w) _ _ hd' (high_match w hy)
    (ed'.trans ((congrArg (F.b.app _) ey.symm).trans (FunctorToTypes.naturality _ _ F.b _ _)))
  obtain ⟨z,hz,zx,zy,_,_⟩ := witness w hx hy hu tv lu rv (sv.trans su.symm)
  exact ⟨z,hz,Maps.ext F.sq ((F.old_eq z).trans ((congrArg (X.δ 0) zx).trans ex))
    ((F.new_eq z).trans ((congrArg (Y.δ 0) zy).trans ey))⟩

end Frame
end GLCFoundations.CoherentNerve.Cocones.Assembly
