import GLCSpanRoutes
import Mathlib.CategoryTheory.Enriched.Opposite

/-! # Reversing coherent simplices by reflecting their path flags

The ordinal is reflected. Inclusion of paths keeps its direction,
so the enrichment on the opposite uses the ordinary tensor symmetry.
-/
open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Reflection
open Corner Right Span
variable {m n : ℕ} {i j l : V.{u} n} {t : SimplexCategoryᵒᵖ}
variable {C : Type v} [Category.{u} C] [SimplicialCategory C]

theorem twice (i : V.{u} n) : flip (flip i) = i := ULift.ext _ _ (Fin.rev_rev _)

def mirror (a : (paths i j).obj t) : (paths (flip j) (flip i)).obj t where
  obj r := {
    I := flip '' (a.obj r).I
    left := ⟨_,(a.obj r).right,rfl⟩
    right := ⟨_,(a.obj r).left,rfl⟩
    left_le := by
      rintro _ ⟨x,h,rfl⟩
      exact Fin.rev_le_rev.mpr ((a.obj r).le_right _ h)
    le_right := by
      rintro _ ⟨x,h,rfl⟩
      exact Fin.rev_le_rev.mpr ((a.obj r).left_le _ h) }
  map {_ _} f := ⟨⟨Set.image_mono (a.map f).1.1⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem mirror_join (a : (paths i j).obj t) (b : (paths j l).obj t) :
    mirror (Right.join a b) = Right.join (mirror b) (mirror a) := by
  apply flags_ext
  intro r
  exact (Set.image_union ..).trans (Set.union_comm ..)

theorem mirror_unit (i : V.{u} n) (t : SimplexCategoryᵒᵖ) :
    mirror (unit (pt i) t) = unit (pt (flip i)) t := by
  apply flags_ext
  intro r
  exact Set.image_singleton

def opposite (d : (SimplicialNerve C) _⦋n⦌) : (SimplicialNerve Cᵒᵖ) _⦋n⦌ where
  obj x := op (d.obj (pt (flip x)))
  map x y := {
    app _ a := (d.map (pt (flip y)) (pt (flip x))).app _ (mirror a)
    naturality := by
      intro r s θ
      funext a
      exact congrFun ((d.map _ _).naturality θ) (mirror a) }
  map_id x := by
    apply NatTrans.ext
    funext t _
    change (d.map _ _).app t (mirror (unit (pt x) t)) = _
    rw [mirror_unit]
    exact congrFun (NatTrans.congr_app (d.map_id _) t) PUnit.unit
  map_comp x y z := by
    apply NatTrans.ext
    funext t a
    change (d.map _ _).app t (mirror (Right.join a.1 a.2)) = _
    rw [mirror_join]
    exact congrFun (NatTrans.congr_app (d.map_comp _ _ _) t) (mirror a.2,mirror a.1)

def restore (d : (SimplicialNerve Cᵒᵖ) _⦋n⦌) : (SimplicialNerve C) _⦋n⦌ where
  obj x := unop (d.obj (pt (flip x)))
  map x y := {
    app _ a := (d.map (pt (flip y)) (pt (flip x))).app _ (mirror a)
    naturality := by
      intro r s θ
      funext a
      exact congrFun ((d.map _ _).naturality θ) (mirror a) }
  map_id x := by
    apply NatTrans.ext
    funext t _
    change (d.map _ _).app t (mirror (unit (pt x) t)) = _
    rw [mirror_unit]
    exact congrFun (NatTrans.congr_app (d.map_id _) t) PUnit.unit
  map_comp x y z := by
    apply NatTrans.ext
    funext t a
    change (d.map _ _).app t (mirror (Right.join a.1 a.2)) = _
    rw [mirror_join]
    exact congrFun (NatTrans.congr_app (d.map_comp _ _ _) t) (mirror a.2,mirror a.1)


private theorem match_flags (d : (SimplicialNerve C) _⦋n⦌) {x y : V.{u} n}
    (hx : i = x) (hy : j = y) (a : (paths i j).obj t) (b : (paths x y).obj t)
    (h : ∀ r, (a.obj r).I = (b.obj r).I) :
    move (congrArg (fun p => d.obj (pt p)) hx) (congrArg (fun p => d.obj (pt p)) hy)
      ((d.map (pt i) (pt j)).app t a) = (d.map (pt x) (pt y)).app t b := by
  subst x y
  rw [flags_ext h]
  rfl

theorem restore_opposite (d : (SimplicialNerve C) _⦋n⦌) : restore (opposite d) = d := by
  apply nerve_ext (d := restore (opposite d)) (e := d) (fun i => congrArg (fun p => d.obj (pt p)) (twice i))
  intro i j t a
  refine match_flags d (twice i) (twice j) (mirror (mirror a)) a ?_
  intro r
  change flip '' (flip '' _) = _
  rw [Set.image_image]
  simp only [twice,Set.image_id']

theorem opposite_restore (d : (SimplicialNerve Cᵒᵖ) _⦋n⦌) : opposite (restore d) = d := by
  apply nerve_ext (d := opposite (restore d)) (e := d) (fun i => congrArg (fun p => d.obj (pt p)) (twice i))
  intro i j t a
  refine match_flags d (twice i) (twice j) (mirror (mirror a)) a ?_
  intro r
  change flip '' (flip '' _) = _
  rw [Set.image_image]
  simp only [twice,Set.image_id']

private theorem move_op {X X' Y Y' : C} (p : X = X') (q : Y = Y')
    (a : (sHom Y X).obj t) :
    move (congrArg op p) (congrArg op q) a = move q p a := by
  subst X' Y'
  rfl

theorem opposite_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (d : (SimplicialNerve C) _⦋n⦌) :
    opposite ((SimplicialNerve C).map θ.op d) =
      (SimplicialNerve Cᵒᵖ).map (turn θ).op (opposite d) := by
  have e (x : V.{u} m) : act θ (flip x) = flip (act (turn θ) x) := (twice (act θ (flip x))).symm
  let h (x : V.{u} m) := congrArg (fun p => d.obj (pt p)) (e x)
  apply nerve_ext (fun i => congrArg op (h i))
  intro i j t a
  let b := ((SimplicialThickening.functor (act θ)).map (pt (flip j)) (pt (flip i))).app t (mirror a)
  let c := mirror (((SimplicialThickening.functor (act (turn θ))).map (pt i) (pt j)).app t a)
  change move (congrArg op (h i)) (congrArg op (h j)) ((d.map _ _).app t b) = _
  rw [move_op]
  refine match_flags d (e j) (e i) b c ?_
  intro r
  change act θ '' (flip '' (a.obj r).I) = flip '' (act (turn θ) '' (a.obj r).I)
  rw [Set.image_image,Set.image_image]
  exact Set.image_congr fun x _ => e x

def nerveIso (C : Type v) [Category.{u} C] [SimplicialCategory C] :
    reverse (SimplicialNerve C) ≅ SimplicialNerve Cᵒᵖ where
  hom := {
    app t d := opposite (C := C) (n := t.unop.len) d
    naturality := by
      intro r s θ
      funext d
      exact (opposite_pull (turn (arr θ.unop)) d).trans (by rw [turn_turn]; rfl) }
  inv := {
    app t d := restore (C := C) (n := t.unop.len) d
    naturality := by
      intro r s θ
      funext d
      change restore ((SimplicialNerve Cᵒᵖ).map (arr θ.unop).op d) =
        (SimplicialNerve C).map (turn (arr θ.unop)).op (restore d)
      have e := opposite_pull (turn (arr θ.unop)) (restore d)
      rw [turn_turn, opposite_restore] at e
      rw [← e, restore_opposite] }
  hom_inv_id := by apply NatTrans.ext; funext t d; exact restore_opposite (C := C) (n := t.unop.len) d
  inv_hom_id := by apply NatTrans.ext; funext t d; exact opposite_restore (C := C) (n := t.unop.len) d

theorem opposite_point (X : C) : opposite (point X) = point (op X) :=
  simplicialNerveVertices.injective rfl

theorem opposite_edge {X Y : C} (f : X ⟶ Y) : opposite (edge f) = edge f.op := by
  rw [← edge_arrow (opposite (edge f))]
  have e : arrow (opposite (edge f)) = f.op := (eHomEquiv SSet).symm_apply_apply f.op
  rw [e]

end GLCFoundations.CoherentNerve.Reflection
