import GLCSpanApex

/-! # The two faces and the common seam of the reconstructed simplex -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z P T : C} {f : F ⟶ G} {g : F ⟶ Z}

open EndpointPath

theorem old_shift (n : ℕ) : shift (shift (initial n)) = initial (n+2) := by
  ext i : 3
  induction i using Fin.cases with
  | zero => rfl
  | succ i => induction i using Fin.cases <;> rfl

theorem seam_last (n : ℕ) : initial (n+1) ≫ seam (n+1) = seam n ≫ initial (n+2) := by
  ext i : 3
  induction i using Fin.cases <;> rfl

theorem align {B D E H X Y : C} (p : B = D) (q : E = H)
    (h : B = X) (k : E = Y) (h' : D = X) (k' : H = Y)
    (a : (sHom B E).obj t) (b : (sHom D H).obj t)
    (e : move h k a = move h' k' b) : move p q a = b := by
  subst D H X Y
  exact e

namespace Panel
variable {A : Box.{u} n ⟶ sHom P T} {c : Side f P 0} (w : Panel c A) (ha : Coherent A)
include ha
theorem initial_face : (SimplicialNerve C).map (shift (shift (initial n))).op (w.apex ha).build =
    (SimplicialNerve C).map (shift (shift (collapse n))).op c.val := by
  rw [old_shift,Apex.initial_eq,flatten,← FunctorToTypes.map_comp_apply,← op_comp,← old_shift,
    flat,← shift_comp,← shift_comp]
  rfl

def scene : Scene f T n where
  val := (w.apex ha).build
  front := by
    have h := congrArg ((SimplicialNerve C).map (base n).op) (w.initial_face ha)
    simp only [← FunctorToTypes.map_comp_apply,← op_comp,base_shift] at h
    exact h.trans c.front
  back := (w.apex ha).obj_last

private theorem read_entry {X : C} (i : V.{u} (n+2)) (p : (leg i).obj t)
    (h : (flatten c n).obj (pt (old i)) = X)
    (a : (sHom X T).obj t) (e : (w.entries i).app t p = move h.symm rfl a) :
    move (((w.apex ha).obj_old i).trans h) (w.scene ha).back
      (((w.scene ha).val.map _ _).app t p) = a := by
  have he := ((w.apex ha).on_leg i p).trans e
  have aux {B D X U : C} (g : B = D) (h : D = X) (k : U = T)
      (z : (sHom B U).obj t) (a : (sHom X T).obj t) (e : move g k z = move h.symm rfl a) :
      move (g.trans h) k z = a := by subst D X U; exact e
  exact aux ((w.apex ha).obj_old i) h (w.scene ha).back _ a he

theorem read_node (i : V.{u} n) (p : (paths (node i) (endTag n)).obj t) :
    move (((w.apex ha).obj_old (liftPt i)).trans (nodeE c i)) (w.scene ha).back
      (((w.scene ha).val.map _ _).app t p) = A.app t (strip p) :=
  w.read_entry ha (liftPt i) p (nodeE c i) _ (w.at_node (i := i) p)

theorem read_movie (a : (Box.{u} n).obj t) (b : I.{u}.obj t) :
    (w.scene ha).readAt (d := 0) (w.scene ha).src_eq a b = w.movie.app t (a,b) := by
  refine (w.read_entry ha (src n) (mixed 0 a b) (srcE c n) _ (w.at_first (mixed 0 a b))).trans ?_
  rw [strip_mixed,bit_mixed]

theorem read_arm (a : (Box.{u} n).obj t) :
    (w.scene ha).readAt (d := 1) (w.scene ha).mid_eq a (clock t 0) = w.armMap.app t a := by
  refine (w.read_entry ha (mid n) (mixed 1 a (clock t 0)) (midE c n) _ (w.at_second (mixed 1 a (clock t 0)))).trans ?_
  rw [strip_mixed]

theorem tip_face (d : Side f T 0)
    (h : ∀ t, w.armMap.app t (empty n t) = (arm d (first 0)).app t (direct t))
    (k : ∀ t b, w.movie.app t (empty n t,b) = (track d (first 0)).app t (direct t,b)) :
    (SimplicialNerve C).map (shift (shift (tip n))).op (w.apex ha).build = d.val := by
  let z : Side f T 0 := {
    val := (SimplicialNerve C).map (shift (shift (tip n))).op (w.apex ha).build
    front := by
      rw [← FunctorToTypes.map_comp_apply,← op_comp,base_shift]
      exact (w.scene ha).front
    back := by
      apply simplicialNerveVertices.injective
      exact (w.scene ha).back }
  suffices z = d from congrArg Wing.val this
  have e := (w.scene ha).wing_empty (m := 0) z rfl
  have e' : turn (collapse 0) = 𝟙 _ := by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _
  rw [e'] at e
  have ez : z.pull (𝟙 _) = z := by
    apply Wing.ext
    simp only [Wing.pull,shift_id,op_id,FunctorToTypes.map_id_apply]
  rw [ez] at e
  rw [← e]
  apply side_ext <;> intro i <;>
    obtain rfl : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  · rw [Scene.wing,Recipe.arm_build]
    apply NatTrans.ext
    funext t p
    rw [unique_path p]
    exact (w.read_arm ha (empty n t)).trans (h t)
  rw [Scene.wing,Recipe.track_build]
  apply NatTrans.ext
  funext t p
  obtain ⟨a,b⟩ := p
  rw [unique_path a]
  exact (w.read_movie ha (empty n t) b).trans (k t b)

variable {c' : Side g P 0} (w' : Panel c' A)
theorem shared (e : (SimplicialNerve C).map (seam 0).op c.val =
    (SimplicialNerve C).map (seam 0).op c'.val)
    (h : ∀ t a, w.movie.app t (a,clock t 0) = w'.movie.app t (a,clock t 0)) :
    (SimplicialNerve C).map (seam (n+1)).op (w.apex ha).build =
    (SimplicialNerve C).map (seam (n+1)).op (w'.apex ha).build := by
  refine Apex.ext_last ?_ ?_ ?_
  · have h1 := w.initial_face ha
    have h2 := w'.initial_face ha
    rw [old_shift] at h1 h2
    simp only [← FunctorToTypes.map_comp_apply,← op_comp,seam_last]
    rw [op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply,h1,h2]
    simp only [← FunctorToTypes.map_comp_apply,← op_comp,seam_shift]
    rw [op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply,e]
  · exact (w.scene ha).back.trans (w'.scene ha).back.symm
  intro i t a b
  let p := ((SimplicialThickening.functor (act (seam (n+1)))).map
      (pt (old i)) (pt (endPt (n+1)))).app t a
  obtain ⟨i⟩ := i
  induction i using Fin.cases with
  | zero =>
    apply align _ _ (w.scene ha).src_eq (w.scene ha).back (w'.scene ha).src_eq (w'.scene ha).back
    have hb : bit p = clock t 0 := by
      apply ULift.ext
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext r
      classical
      change (if mid (n+1) ∈ act (seam (n+1)) '' (a.obj r).I then (1 : Fin 2) else 0) = 0
      rw [if_neg]
      rintro ⟨⟨x⟩,hx,e⟩
      clear hx
      induction x using Fin.cases
      · exact (src_mid _).ne e
      case succ j =>
        have hlt : mid (n+1) < act (seam (n+1)) (ULift.up.{u} j.succ) :=
          Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _)
        exact hlt.ne e.symm
    refine (w.read_entry ha (src n) p (srcE c n) _ (w.at_first p)).trans ?_
    refine Eq.trans ?_ (w'.read_entry ha (src n) p (srcE c' n) _ (w'.at_first p)).symm
    rw [hb]
    exact h _ _
  | succ j =>
    let i : V.{u} n := ULift.up j
    exact align _ _ (((w.apex ha).obj_old (liftPt i)).trans (nodeE c i)) (w.scene ha).back
      (((w'.apex ha).obj_old (liftPt i)).trans (nodeE c' i)) (w'.scene ha).back _ _
      ((w.read_node ha i p).trans (w'.read_node ha i p).symm)

end Panel
end GLCFoundations.CoherentNerve.Span.Under
