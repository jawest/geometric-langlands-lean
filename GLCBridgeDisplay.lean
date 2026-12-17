import GLCBridgeRead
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

/-- At every flag the second bit interpolates from the prescribed
target track to the image of the source track. The last coordinate
is the original adjacent-edge parameter. -/
@[ext] structure Display (b d : Data f 0) (n : ℕ) where
  x : ∀ i : V.{u} n, link i ⟶ sHom (apex b) (apex d)
  sq : ∀ l (i : V.{u} n), (link i ⊗ I) ⊗ I ⟶ sHom (F l) (apex d)
  seam : ∀ l i t (p : (link i).obj t) (s : I.obj t), (sq l i).app t ((p,s),clock t 1) =
    (pre (f l) _).app t ((sq (l+1) i).app t ((p,s),clock t 0))
  low : ∀ l i t (p : (link i).obj t) (r : I.obj t),
    (sq l i).app t ((p,clock t 0),r) = (track d l).app t r
  high : ∀ l i t (p : (link i).obj t) (r : I.obj t),
    (sq l i).app t ((p,clock t 1),r) =
      (sHomComp _ _ _).app t ((track b l).app t r,(x i).app t p)
  join : ∀ {i j : V.{u} n} {t} (p : (link i).obj t) (c : (paths (bump i) (bump j)).obj t),
    (x j).app t (Right.join p c) = (x i).app t p
  trim : ∀ l {i j : V.{u} n} {t} (p : (link i).obj t) (c : (paths (bump i) (bump j)).obj t)
    (s r : I.obj t), (sq l j).app t ((Right.join p c,s),r) = (sq l i).app t ((p,s),r)

abbrev Out (b d : Data f 0) := Cylinder.Mapped (X := under (sequence f)) b d

namespace Out
variable (z : (Out b d) _⦋n⦌)
abbrev raw : Data f (n+1) := z.val.val
theorem front : (raw z).pull (frontPt n) = b := z.val.property
theorem tail : (raw z).pull (drop n) = d.pull (zero n) := z.property
def cell : Cell (peak (apex d) n) (apex b) where
  val := (raw z).tip
  base := congrArg apex (front z)
  tail := by
    have e : d.tip = point (apex d) := simplicialNerveVertices.injective rfl
    exact (congrArg ConeData.tip (tail z)).trans (congrArg (nerve.{u}.map (zero n).op) e)

theorem top (l) (p : (link (first.{u} (n+1))).obj t) (r : I.obj t) :
    Right.move rfl (cell z).base (((view (raw z)).run l (first _)).app t (p,r)) =
      (track b l).app t r := by
  have h := view_eq (front z) (i := first 0) (l := l) (p := direct t) (r := r) (cell z).base
  rw [view_pull] at h
  rw [show p = Cell.pushed (v := first 0) (frontPt n) (direct t) from (stem_unique p).trans (stem_unique _).symm]
  exact h

theorem low (l) (p : (link i).obj t) (r : I.obj t) :
    Right.move rfl ((cell z).node i) (((view (raw z)).run l (bump i)).app t (start p,r)) =
      (track d l).app t r := by
  have h := view_eq (tail z) (i := i) (l := l) (p := p) (r := r) ((cell z).node i)
  rw [view_pull,view_pull,single (Cell.pushed (zero n) p)] at h
  exact h

theorem high (l) (p : (link i).obj t) (r : I.obj t) :
    Right.move rfl ((cell z).node i) (((view (raw z)).run l (bump i)).app t (finish p,r)) =
      (sHomComp _ _ _).app t ((track b l).app t r,((cell z).read.run i).app t p) := by
  have h : (onTail (cell z).val (first _) (bump i)).app t (upPath p) =
      ((cell z).val.map _ _).app t p :=
    same_val (x := first _) (y := bump i) (tail_pad (a := (cell z).val))
      (bumped (cell z).val (first _)) (bumped (cell z).val (bump i)) rfl rfl p
  rw [finish,Grid.law]
  erw [Right.move_comp _ (cell z).base,top]
  exact congrArg (fun v => (sHomComp _ _ _).app t ((track b l).app t r,
    Right.move (cell z).base ((cell z).node i) v)) h

end Out


theorem move_pre {A B : Kan.{u}} (g : A ⟶ B) (e : X = Y) (x : (sHom B X).obj t) :
    Right.move rfl e ((pre g X).app t x) = (pre g Y).app t (Right.move rfl e x) := by
  subst Y
  rfl

theorem right_unit {A B : Kan.{u}} (x : (sHom A B).obj t) :
    (sHomComp _ _ _).app t (x,unit B t) = x :=
  congrFun (NatTrans.congr_app (e_comp_id SSet A B) t) x

namespace Out
variable (z : (Out b d) _⦋n⦌)
def display : Display b d n where
  x := (cell z).read.run
  sq l i := (insert i ▷ I) ≫ (view (raw z)).run l (bump i) ≫ relabel rfl ((cell z).node i)
  seam := by
    intro l i t p s
    change Right.move rfl ((cell z).node i) (((view (raw z)).run l (bump i)).app t
      (ins p s,clock t 1)) = _
    rw [Grid.seam]
    exact move_pre (f l) ((cell z).node i) _
  low := by
    intro l i t p r
    change Right.move rfl ((cell z).node i) (((view (raw z)).run l (bump i)).app t
      (ins p _,r)) = _
    rw [ins_start,low]
  high := by
    intro l i t p r
    change Right.move rfl ((cell z).node i) (((view (raw z)).run l (bump i)).app t
      (ins p _,r)) = _
    rw [ins_finish]
    exact high z l p r
  join := by
    intro i j t p c
    rw [Port.law,peak_unit]
    exact right_unit _
  trim := by
    intro l i j t p c s r
    change Right.move rfl ((cell z).node j) (((view (raw z)).run l (bump j)).app t
      (ins (Right.join p c) s,r)) = _
    erw [ins_join,Grid.law,Right.move_comp _ ((cell z).node i)]
    have e := lift_tail_all (cell z) c
    rw [peak_unit] at e
    exact (congrArg (fun v => (sHomComp _ _ _).app t
      (Right.move rfl ((cell z).node i) (((view (raw z)).run l (bump i)).app t (ins p s,r)),v)) e).trans
        (right_unit _)
end Out
end GLCFoundations.Spaces.Bridge
