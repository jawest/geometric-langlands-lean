import GLCUnionFlagRows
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

abbrev row (c : Data (stages F A) n) := rows (view c)
abbrev apex (b : Data (stages F A) 0) := atPt b.tip (first 0)
abbrev track (b : Data (stages F A) 0) (t) := (row b (first 0)).app t (direct t)

theorem suffix (c : Data (stages F A) n) (p : (link i).obj t) (x : (paths (bump i) (bump j)).obj t) :
    (row c j).app t (Right.join p x) =
      (Times _ _ _).app t ((row c i).app t p,(Bridge.onTail c.tip i j).app t x) := by
  obtain ⟨x,rfl⟩ := Sums.tail_surj x
  have h : (Bridge.onTail c.tip i j).app t (upPath x) = (c.tip.map _ _).app t x :=
    same_val (x := i) (y := j) (tail_pad (a := c.tip)) (bumped c.tip i) (bumped c.tip j) rfl rfl x
  rw [h]
  exact law (view c) p x

theorem row_pull (c : Data (stages F A) n) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : V.{u} m)
    (p : (link i).obj t) :
    (row (c.pull θ) i).app t p = (row c (act θ i)).app t (Cell.pushed θ p) := by
  apply test
  intro r f z
  obtain ⟨q,d,j,x,u,rfl⟩ := onto z
  rw [nat,nat]
  refine (collect_at _ d j x u _).trans (Eq.trans ?_ (collect_at _ d j x u _).symm)
  have h := read_natural c d (𝟙 ⦋q⦌) θ u ((link i).map f p)
  rw [send_id] at h
  exact congrArg (fun y => (Spaces.eval _ (atPt c.tip (act θ i)).val).app r (x,y)) h

def castTo (X : SSet.{u}) (e : Z = W) : maps X Z.val ⟶ maps X W.val :=
  eqToHom (congrArg (fun a : Kan.{u} => maps X a.val) e)

theorem shift_times {B : Kan.{u}} (e : Z = W) (l : Y = B) (x : (maps X Y.val).obj t)
    (a : (sHom Y Z).obj t) :
    (castTo X e).app t ((Times X Y Z).app t (x,a)) =
      (Times X B W).app t ((castTo X l).app t x,Right.move l e a) := by
  subst W B
  rfl

theorem right_id (x : (maps X Z.val).obj t) :
    (Times X Z Z).app t (x,unit Z t) = x :=
  congrFun (NatTrans.congr_app (MonoidalClosed.comp_id X Z.val) t) x

end Resolution
end GLCFoundations.Spaces.Subsets
