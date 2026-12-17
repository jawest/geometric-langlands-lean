import GLCApexLiftRealize

/-! # Pure faces and reindexing of collapsed paths -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath
variable (d : StringOf X p) (a : (ambient k) _⦋n⦌)
  (h : a.obj (pt (first n)) = model X)
  {i i' : V.{u} p} {j j' : V.{u} n}

theorem front_eq :
    (ambient k).map (front p n).op (realize X d a h) = strict (d ⋙ stages X) := by
  apply nerve_ext (fun i => labL X d a i)
  intro i j t b
  let v := ((SimplicialThickening.functor (act (front p n))).map (pt i) (pt j)).app t b
  change Right.move (labL X d a i) (labL X d a j)
    ((grid X d a h (L n i) (L n j)).app t v) = baseValue X d v
  rw [gridL]
  exact move_move (labL X d a i).symm (labL X d a j).symm _

theorem back_eq :
    (ambient k).map (back p n).op (realize X d a h) = a := by
  apply nerve_ext (fun i => labR X d a i)
  intro i j t b
  let v := ((SimplicialThickening.functor (act (back p n))).map (pt i) (pt j)).app t b
  have e : short v = b := by
    apply flags_ext
    intro r
    rw [short,push_set]
    change act (crush p n) '' (act (back p n) '' _) = _
    rw [Set.image_image]
    exact (Set.image_congr (fun x _ => crushR (p := p) x)).trans (Set.image_id _)
  change Right.move (labR X d a i) (labR X d a j)
    ((grid X d a h (R p i) (R p j)).app t v) = _
  erw [gridR,cancel_move,tailVal,e]
variable (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (e : act g (first.{u} m) = first n)
abbrev pull := (ambient k).map g.op a
def start (e : act g (first.{u} m) = first n) (h : obj a (first n) = model X) :
    obj (pull a g) (first m) = model X := (congrArg (obj a) e).trans h

theorem leg_map (e : act g (first.{u} m) = first n) {x : V.{u} q} {y : V.{u} m}
    (b : (cross x y).obj t) :
    leg ((push (act (both f g)) (moveL f g x) (moveR f g y)).app t b) =
      (push (act g) e rfl).app t (leg b) := by
  apply flags_ext
  intro r
  rw [leg,push_set,push_set,push_set,leg,push_set,Set.image_image,Set.image_image]
  exact Set.image_congr fun z _ => square f g e z

theorem short_map (e : act g (first.{u} m) = first n) {x y : V.{u} m}
    (b : (paths (R q x) (R q y)).obj t) :
    short ((push (act (both f g)) (moveR f g x) (moveR f g y)).app t b) =
      (push (act g) rfl rfl).app t (short b) := by
  apply flags_ext
  intro r
  rw [short,push_set,push_set,push_set,short,push_set,Set.image_image,Set.image_image]
  exact Set.image_congr fun z _ => square f g e z

end GLCFoundations.FieldStages.Weights.Transport
