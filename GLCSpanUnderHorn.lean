import GLCSpanJoinLift
import GLCSpanUnder

/-!
# The full span undercategory has inner horn fillers

First fill the common face over the given target simplex. Lift each wing
over that very same face. The two initial edges are recovered on any
retained face of the original horn.
-/
open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Span.Under
open Right
variable {n m : ℕ} {X Y : SSet.{u}} {i : Fin (n+3)}

theorem InnerLift.horn {p : X ⟶ Y} (hp : InnerLift p) (h₀ : 0 < i) (hn : i < Fin.last (n+2)) :
    HasLiftingProperty Λ[n+2,i].ι p := by
  constructor
  intro a b sq
  obtain ⟨y,rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  have e : ((Fan.read a).map p).Matches y := by
    intro j hj
    exact (congrFun (NatTrans.congr_app sq.w _) (SSet.horn.face i j hj)).symm
  obtain ⟨x,hx,r⟩ := hp h₀ hn _ _ e
  refine ⟨⟨SSet.yonedaEquiv.symm x,?_,?_⟩⟩
  · apply SSet.horn.hom_ext
    intro j hj
    exact hx j hj
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact r

theorem InnerLift.source {p : X ⟶ Y} (hp : InnerLift p) [SSet.Quasicategory Y] :
    SSet.Quasicategory X := by
  apply SSet.quasicategory_of_filler
  intro n i a h₀ hn
  obtain ⟨y,hy⟩ := ((Fan.read a).map p).fill h₀ hn
  obtain ⟨x,hx,_⟩ := hp h₀ hn _ _ hy
  exact ⟨x,hx⟩

theorem seam_face (n : ℕ) : seam n = SimplexCategory.δ (0 : Fin (n+2)).succ :=
  shift_face 0

theorem tail_face (n : ℕ) : tailBlock n = SimplexCategory.δ 0 ≫ seam n := by
  ext x : 3
  rfl

theorem seam_app (z : X _⦋n+2⦌) :
    (drop (D X)).app (op ⦋n⦌) z = X.map (seam n).op z := by
  rw [seam_face]
  exact D_face 0 z

theorem tail_app (z : X _⦋n+2⦌) :
    X.δ 0 ((drop (D X)).app (op ⦋n⦌) z) = X.map (tailBlock n).op z := by
  rw [seam_app,tail_face,op_comp,FunctorToTypes.map_comp_apply]
  rfl

/-- The two shifts give exactly the face j+2 of the joined simplex. -/
theorem wing_face (j : Fin (n+2)) (z : X _⦋n+3⦌) :
    (D (D X)).δ j z = X.δ j.succ.succ z := by rw [D_face,D_face]

variable (f g : X _⦋1⦌)

def wingLeft : under f g ⟶ D (D X) where
  app _ x := x.left
  naturality _ _ _ := rfl

def wingRight : under f g ⟶ D (D X) where
  app _ x := x.right
  naturality _ _ _ := rfl

theorem shared_map : wingLeft f g ≫ drop (D X) = wingRight f g ≫ drop (D X) := by
  apply NatTrans.ext
  funext t x
  exact (seam_app (n := t.unop.len) x.left).trans (x.shared.trans (seam_app x.right).symm)

private theorem front_from_face {x : X _⦋n+4⦌} {z : X _⦋n+3⦌}
    (e : (D (D X)).δ (0 : Fin (n+3)) x = z)
    (h : X.map (base (n+1)).op z = f) : X.map (base (n+2)).op x = f := by
  change X.map (shift (shift (SimplexCategory.δ 0))).op x = z at e
  rw [← e,← FunctorToTypes.map_comp_apply,← op_comp,base_shift] at h
  exact h

theorem target_lift [SSet.Quasicategory X] : InnerLift (target f g) := by
  intro n i h₀ hn w y h
  let L := w.map (wingLeft f g)
  let R := w.map (wingRight f g)
  have ht : ((L.map (drop (D X))).map (drop X)).Matches y := by
    intro j hj
    exact (h j hj).trans (tail_app (n := n+1) (w.face j hj).left).symm
  obtain ⟨z,hz,ez⟩ := drop_lift X h₀ hn _ _ ht
  have hr : (R.map (drop (D X))).Matches z := by
    intro j hj
    exact (hz j hj).trans (congrFun (NatTrans.congr_app (shared_map f g) _) (w.face j hj))
  obtain ⟨l,hl,el⟩ := lift_wing h₀ hn L z hz
  obtain ⟨r,hm,er⟩ := lift_wing h₀ hn R z hr
  let hzero := h₀.ne
  have ef := front_from_face f (hl 0 hzero) (w.face 0 hzero).front
  have eg := front_from_face g (hm 0 hzero) (w.face 0 hzero).other
  have es : X.map (seam (n+2)).op l = X.map (seam (n+2)).op r :=
    (seam_app (X := X) (n := n+2) l).symm.trans (el.trans (er.symm.trans (seam_app (X := X) (n := n+2) r)))
  refine ⟨⟨l,r,ef,eg,es⟩,fun j hj => Joined.ext (hl j hj) (hm j hj),?_⟩
  exact (tail_app (X := X) (n := n+2) l).symm.trans ((congrArg (X.δ 0) el).trans ez)

theorem target_inner_horn [SSet.Quasicategory X] (h₀ : 0 < i) (hn : i < Fin.last (n+2)) :
    HasLiftingProperty Λ[n+2,i].ι (target f g) := InnerLift.horn (target_lift f g) h₀ hn

theorem quasicategory [SSet.Quasicategory X] : SSet.Quasicategory (under f g) :=
  InnerLift.source (target_lift f g)

end GLCFoundations.CoherentNerve.Span.Under
